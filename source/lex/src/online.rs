use std::{
    collections::HashMap,
    fs,
    io::{BufWriter, Write},
    path::Path,
    rc::Rc,
    time::{Duration, Instant},
};

use tree_sitter::{Language, Parser, Query, Tree};

use crate::{
    ReferenceQuery,
    path_rule::{Rule, Selector},
    rewrite_index::{Delta, Factored, Paths, Projection, Range, Scopes, Symbols, range_change},
    rules,
    workload::{Workload, edit},
};

type FileChange = (usize, Option<usize>, Option<usize>);

struct Materialized {
    ranges: Vec<Rc<[Range]>>,
    path_states: Vec<u64>,
    query_cache: HashMap<(usize, usize), Rc<[Range]>>,
}

impl Materialized {
    fn new(files: usize) -> Self {
        Self {
            ranges: vec![Rc::default(); files],
            path_states: Vec::new(),
            query_cache: HashMap::new(),
        }
    }

    fn update(
        &mut self,
        pairs: &[FileChange],
        mut select: impl FnMut(&mut Self, usize, usize) -> Rc<[Range]>,
    ) -> Vec<(usize, Delta)> {
        pairs
            .iter()
            .map(|&(file, _, after)| {
                let next = after.map_or_else(Rc::default, |blob| select(self, file, blob));
                let delta = range_change(&self.ranges[file], &next);
                self.ranges[file] = next;
                (file, delta)
            })
            .collect()
    }
}

enum Engine {
    Dag(Factored, bool, Option<Vec<Scopes>>),
    Paths(Paths, Materialized),
    Native(Materialized, bool),
}

impl Engine {
    fn ingest(
        &mut self,
        tree: &Tree,
        source: &[u8],
        pattern: &Query,
        symbols: &mut Symbols,
    ) -> usize {
        match self {
            Self::Dag(dag, _, _) => {
                let id = dag.dag.blobs();
                dag.dag
                    .push(&Projection::read(tree, source, pattern, symbols));
                id
            }
            Self::Paths(paths, _) => {
                let id = paths.blobs();
                paths.push(&Projection::read(tree, source, pattern, symbols));
                id
            }
            Self::Native(_, _) => unreachable!(),
        }
    }
}

pub fn run(args: &[String]) {
    assert_eq!(
        args.len(),
        5,
        "usage: java-rewrite online WORKLOAD RULES dag|dag-cst|dag-sparse-neg|dag-full|paths|native|oracle OUTPUT STRIDE"
    );
    let input = Instant::now();
    let workload = Workload::read(Path::new(&args[0]));
    let inputs = rules(Path::new(&args[1]));
    let mut engine = match args[2].as_str() {
        "dag" => Engine::Dag(Factored::default(), true, None),
        "dag-sparse-neg" => Engine::Dag(Factored::sparse_complement(), true, None),
        "dag-cst" => Engine::Dag(
            Factored::default(),
            true,
            Some((0..workload.files).map(|_| Scopes::default()).collect()),
        ),
        "dag-full" => Engine::Dag(Factored::default(), false, None),
        "paths" => Engine::Paths(Paths::default(), Materialized::new(workload.files)),
        "native" => Engine::Native(Materialized::new(workload.files), true),
        "oracle" => Engine::Native(Materialized::new(workload.files), false),
        kind => panic!("unknown online replay engine {kind}"),
    };
    let output = Path::new(&args[3]);
    let stride: usize = args[4].parse().unwrap();
    assert!(stride != 0);
    fs::create_dir_all(output).unwrap();
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let pattern = Query::new(
        &language,
        "(method_invocation name: (identifier) @name) @hit",
    )
    .unwrap();
    let mut parser = Parser::new();
    parser.set_language(&language).unwrap();
    let mut symbols = Symbols::default();
    let mut active = vec![None; workload.files];
    let mut trees = vec![None; workload.files];
    let mut indexed = vec![None; workload.sources.len()];
    let mut selector = Selector::empty(0);
    let mut current_rule = None;
    let mut query = None;
    let mut series = BufWriter::new(fs::File::create(output.join("commits.tsv")).unwrap());
    let mut signed = BufWriter::new(fs::File::create(output.join("signed.tsv")).unwrap());
    fs::write(
        output.join("input.tsv"),
        format!("input_s\n{:.9}\n", input.elapsed().as_secs_f64()),
    )
    .unwrap();
    writeln!(series, "commit\tclass\trule\tchanged_files\tnew_blobs\tnew_shapes\tparse_s\tindex_s\tcompile_s\tdifference_s\twrite_s\twall_s\tremoved\tadded").unwrap();

    for (step, revision) in workload.versions.iter().enumerate() {
        let start = Instant::now();
        let switched = step % stride == 0;
        let ordinal = (step / stride) % inputs.len();
        let mut pairs: Vec<FileChange> = if switched {
            active
                .iter()
                .enumerate()
                .map(|(file, &blob)| (file, blob, blob))
                .collect()
        } else {
            Vec::with_capacity(revision.updates.len())
        };
        let (mut parse_time, mut index_time) = (Duration::ZERO, Duration::ZERO);
        let mut blobs = 0;
        let before_shapes = if let Engine::Dag(index, ..) = &engine {
            index.dag.size().0
        } else {
            0
        };
        let before_symbols = (symbols.names.len(), symbols.labels.len());
        for &(file, after) in &revision.updates {
            let before: Option<usize> = active[file];
            if before == after {
                continue;
            }
            if switched {
                pairs[file].2 = after;
            } else {
                pairs.push((file, before, after));
            }
            active[file] = after;
            let Some(after) = after else {
                trees[file] = None;
                if let Engine::Dag(_, _, Some(cache)) = &mut engine {
                    cache[file] = Scopes::default();
                }
                continue;
            };
            let source = &workload.sources[after];
            let parse = Instant::now();
            let mut previous: Option<Tree> = trees[file].take();
            if matches!(engine, Engine::Native(_, false)) {
                previous = None;
            }
            if let (Some(previous), Some(before)) = (&mut previous, before) {
                previous.edit(&edit(&workload.sources[before], source));
            }
            let tree = parser.parse(source, previous.as_ref()).unwrap();
            parse_time += parse.elapsed();
            let index = Instant::now();
            let existing = indexed[after];
            let imported = match &mut engine {
                Engine::Dag(dag, _, Some(cache)) => Some(cache[file].push(
                    &mut dag.dag,
                    &tree,
                    source,
                    &pattern,
                    &mut symbols,
                    previous.is_some(),
                )),
                Engine::Dag(..) | Engine::Paths(..) if existing.is_none() => {
                    Some(engine.ingest(&tree, source, &pattern, &mut symbols))
                }
                _ => None,
            };
            if let Some(id) = imported {
                index_time += index.elapsed();
                if existing.is_none() {
                    indexed[after] = Some(id);
                    blobs += 1;
                }
            }
            drop(previous);
            trees[file] = Some(tree);
        }
        if switched {
            pairs.retain(|&(_, before, after)| before.is_some() || after.is_some());
        } else {
            pairs.sort_unstable_by_key(|&(file, _, _)| file);
        }
        let index = Instant::now();
        let new_shapes = if let Engine::Dag(indexer, ..) = &mut engine {
            indexer.finish();
            indexer.dag.size().0 - before_shapes
        } else {
            0
        };
        index_time += index.elapsed();

        let compile = Instant::now();
        if switched {
            let source = fs::read_to_string(&inputs[ordinal]).unwrap();
            let rule = Rule::parse(&source, &language);
            if matches!(engine, Engine::Native(..)) {
                query = Some(ReferenceQuery::compile(&source, &language, &rule));
            } else {
                current_rule = Some(rule);
            }
            if let Engine::Paths(_, results) = &mut engine {
                results.path_states.clear();
            }
        }
        let next = current_rule
            .as_ref()
            .filter(|_| switched || before_symbols != (symbols.names.len(), symbols.labels.len()))
            .map(|rule| rule.compile(&symbols.names, &symbols.labels));
        let current = next.as_ref().unwrap_or(&selector);
        let compile_time = compile.elapsed();

        let difference = Instant::now();
        let delta = match &mut engine {
            Engine::Dag(index, incremental, _) => {
                for (_, before, after) in &mut pairs {
                    *before = before.map(|blob| indexed[blob].unwrap());
                    *after = after.map(|blob| indexed[blob].unwrap());
                }
                index.replay(&selector, current, &symbols.labels, &pairs, *incremental)
            }
            Engine::Paths(index, results) => results.update(&pairs, |results, _, blob| {
                index
                    .select(indexed[blob].unwrap(), current, &mut results.path_states)
                    .into()
            }),
            Engine::Native(results, cache) => results.update(&pairs, |results, file, blob| {
                let scan = || -> Rc<[Range]> {
                    query
                        .as_ref()
                        .unwrap()
                        .select(trees[file].as_ref().unwrap(), &workload.sources[blob])
                        .into_iter()
                        .collect::<Vec<_>>()
                        .into()
                };
                if *cache {
                    results
                        .query_cache
                        .entry((ordinal, blob))
                        .or_insert_with(scan)
                        .clone()
                } else {
                    scan()
                }
            }),
        };
        let difference_time = difference.elapsed();
        if let Some(next) = next {
            selector = next;
        }

        let write = Instant::now();
        let id = &revision.commit;
        writeln!(signed, "C\t{id}\t{ordinal}").unwrap();
        let (mut removed, mut added) = (0, 0);
        for (file, (before, after)) in delta {
            removed += before.len();
            added += after.len();
            for (low, high) in before {
                writeln!(signed, "-\t{file}\t{low}\t{high}").unwrap();
            }
            for (low, high) in after {
                writeln!(signed, "+\t{file}\t{low}\t{high}").unwrap();
            }
        }
        signed.flush().unwrap();
        let write_time = write.elapsed();
        let class = match (step, switched, revision.updates.is_empty()) {
            (0, _, _) => "initial",
            (_, true, true) => "rule",
            (_, true, false) => "joint",
            (_, false, true) => "idle",
            _ => "code",
        };
        writeln!(series, "{id}\t{class}\t{ordinal}\t{}\t{blobs}\t{new_shapes}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{removed}\t{added}",
            revision.updates.len(), parse_time.as_secs_f64(), index_time.as_secs_f64(), compile_time.as_secs_f64(),
            difference_time.as_secs_f64(), write_time.as_secs_f64(), start.elapsed().as_secs_f64()).unwrap();
    }
}
