#[path = "../editor.rs"]
mod editor;
#[path = "../online.rs"]
mod online;
#[path = "../path_rule.rs"]
mod path_rule;
#[path = "../rewrite_index.rs"]
mod rewrite_index;
#[cfg(feature = "phase9-service")]
#[path = "../service_memory.rs"]
mod service_memory;
#[cfg(feature = "phase9-service")]
#[path = "../shape_pool.rs"]
mod shape_pool;
#[path = "../workload.rs"]
mod workload;

use std::{
    collections::{BTreeSet, HashMap},
    env, fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    rc::Rc,
    time::{Duration, Instant},
};

use streaming_iterator::StreamingIterator;
use tree_sitter::{Language, Parser, Query, QueryCursor, Tree};

use path_rule::{Rule, Selector};
use rewrite_index::{CachedPaths, Dag, Delta, Factored, Paths, Projection, Range, Symbols};
use workload::Workload;

enum Engine {
    Dag(Dag),
    Factored(Factored),
    Paths(Paths),
    CachedPaths(CachedPaths),
    Oracle(Vec<Tree>),
}

impl Engine {
    fn new(name: &str) -> Self {
        match name {
            "dag" => Self::Dag(Dag::default()),
            "suffixes" => Self::Factored(Factored::default()),
            "suffixes-sparse-neg" => Self::Factored(Factored::sparse_complement()),
            "suffixes-compact" => Self::Factored(Factored::compact()),
            "suffixes-fresh" => Self::Factored(Factored::rebuild()),
            "paths" => Self::Paths(Paths::default()),
            "oracle" | "oracle-cached" => Self::Oracle(Vec::new()),
            other if other.starts_with("paths-budget-") => {
                let kib: usize = other["paths-budget-".len()..].parse().unwrap();
                Self::CachedPaths(CachedPaths::new(kib * 1024))
            }
            other if other.starts_with("suffixes-compact-budget-") => {
                let kib: usize = other["suffixes-compact-budget-".len()..].parse().unwrap();
                Self::Factored(Factored::budget(kib * 1024))
            }
            _ => panic!("unknown replay engine {name}"),
        }
    }

    fn index(&mut self, language: &Language, sources: &[Vec<u8>]) -> (Symbols, Duration, Duration) {
        let pattern = Query::new(
            language,
            "(method_invocation name: (identifier) @name) @hit",
        )
        .unwrap();
        let mut parser = Parser::new();
        parser.set_language(language).unwrap();
        let mut symbols = Symbols::default();
        let mut parse = Duration::ZERO;
        let mut index = Duration::ZERO;
        for source in sources {
            let start = Instant::now();
            let tree = parser.parse(source, None).unwrap();
            parse += start.elapsed();
            let start = Instant::now();
            match self {
                Self::Dag(dag) => {
                    dag.push(&Projection::read(&tree, source, &pattern, &mut symbols))
                }
                Self::Factored(indexer) => {
                    indexer
                        .dag
                        .push(&Projection::read(&tree, source, &pattern, &mut symbols))
                }
                Self::Paths(paths) => {
                    paths.push(&Projection::read(&tree, source, &pattern, &mut symbols))
                }
                Self::CachedPaths(paths) => {
                    paths
                        .index
                        .push(&Projection::read(&tree, source, &pattern, &mut symbols))
                }
                Self::Oracle(trees) => trees.push(tree),
            }
            index += start.elapsed();
        }
        if let Self::Factored(indexer) = self {
            let start = Instant::now();
            indexer.finish();
            index += start.elapsed();
        }
        (symbols, parse, index)
    }

    fn sizes(&self) -> (usize, usize) {
        match self {
            Self::Dag(dag) => dag.size(),
            Self::Factored(indexer) => indexer.dag.size(),
            Self::Paths(paths) => paths.size(),
            Self::CachedPaths(paths) => paths.index.size(),
            Self::Oracle(trees) => (trees.len(), 0),
        }
    }

    fn suffix_usage(&self) -> (usize, usize) {
        match self {
            Self::Factored(index) => index.suffix_usage(),
            _ => (0, 0),
        }
    }

    fn plan_payload_bytes(&self) -> usize {
        match self {
            Self::Factored(index) => index.plan_payload_bytes(),
            Self::CachedPaths(index) => index.plan_payload_bytes(),
            _ => 0,
        }
    }

    fn retained_usage(&self) -> (usize, usize) {
        match self {
            Self::Factored(index) => index.retained_usage(),
            Self::CachedPaths(index) => index.retained_usage(),
            _ => (0, 0),
        }
    }
}

fn run_query(
    query: &Query,
    tree: &Tree,
    source: &[u8],
    ancestor: Option<(u16, bool)>,
) -> BTreeSet<Range> {
    let hit = query.capture_index_for_name("hit").unwrap();
    let mut cursor = QueryCursor::new();
    let mut matches = cursor.matches(query, tree.root_node(), source);
    let mut ranges = BTreeSet::new();
    while let Some(found) = matches.next() {
        for capture in found.captures.iter().filter(|item| item.index == hit) {
            if let Some((kind, negated)) = ancestor {
                let exists = std::iter::successors(capture.node.parent(), |node| node.parent())
                    .any(|node| node.kind_id() == kind);
                if exists == negated {
                    continue;
                }
            }
            ranges.insert((
                capture.node.start_byte() as u32,
                capture.node.end_byte() as u32,
            ));
        }
    }
    ranges
}

struct ReferenceQuery {
    contextual: Query,
    base: Option<Query>,
    ancestor: Option<(u16, bool)>,
}

impl ReferenceQuery {
    fn compile(source: &str, language: &Language, rule: &Rule) -> Self {
        let contextual = Query::new(language, source).unwrap();
        let base = (rule.negated && rule.ancestor.is_none()).then(|| {
            Query::new(
                language,
                &format!(
                    "((method_invocation name: (identifier) @name) @hit (#eq? @name \"{}\"))",
                    rule.name,
                ),
            )
            .unwrap()
        });
        Self {
            contextual,
            base,
            ancestor: rule.ancestor.map(|kind| (kind, rule.negated)),
        }
    }

    fn select(&self, tree: &Tree, source: &[u8]) -> BTreeSet<Range> {
        let contextual = run_query(&self.contextual, tree, source, self.ancestor);
        match &self.base {
            Some(base) => run_query(base, tree, source, None)
                .difference(&contextual)
                .copied()
                .collect(),
            None => contextual,
        }
    }
}

type NativeMatches = Vec<BTreeSet<Range>>;

fn oracle_matches(trees: &[Tree], sources: &[Vec<u8>], query: &ReferenceQuery) -> NativeMatches {
    trees
        .iter()
        .zip(sources)
        .map(|(tree, source)| query.select(tree, source))
        .collect()
}

fn oracle_delta(previous: &NativeMatches, next: &NativeMatches) -> Vec<Delta> {
    previous
        .iter()
        .zip(next)
        .map(|(old, new)| {
            (
                old.difference(new).copied().collect(),
                new.difference(old).copied().collect(),
            )
        })
        .collect()
}

fn write_delta(output: &mut impl Write, episode: usize, deltas: &[Delta]) -> std::io::Result<()> {
    writeln!(output, "E\t{episode}")?;
    for (id, (removed, added)) in deltas.iter().enumerate() {
        for &(start, end) in removed {
            writeln!(output, "-\t{id}\t{start}\t{end}")?;
        }
        for &(start, end) in added {
            writeln!(output, "+\t{id}\t{start}\t{end}")?;
        }
    }
    Ok(())
}

fn write_history<T>(
    output: &mut impl Write,
    episode: usize,
    work: &Workload,
    deltas: &[(Vec<T>, Vec<T>)],
) -> std::io::Result<()> {
    let mut active: Vec<Option<usize>> = vec![None; work.files];
    let (mut removed, mut added) = (0, 0);
    for revision in &work.versions {
        for &(file, next) in &revision.updates {
            if let Some(old) = active[file] {
                let (dropped, inserted) = &deltas[old];
                removed -= dropped.len();
                added -= inserted.len();
            }
            if let Some(next) = next {
                removed += deltas[next].0.len();
                added += deltas[next].1.len();
            }
            active[file] = next;
        }
        writeln!(output, "{episode}\t{}\t{removed}\t{added}", revision.commit)?;
    }
    Ok(())
}

fn rules(directory: &Path) -> Vec<PathBuf> {
    fs::read_to_string(directory.join("schedule.txt"))
        .unwrap()
        .lines()
        .map(|name| directory.join(name))
        .collect()
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    #[cfg(feature = "phase9-service")]
    if args.first().is_some_and(|arg| arg == "editor-service") {
        editor::service::run(&args[1..]);
        return;
    }
    #[cfg(feature = "phase9-service")]
    if args
        .first()
        .is_some_and(|arg| arg == "editor-service-delta")
    {
        editor::service::run_delta(&args[1..]);
        return;
    }
    #[cfg(feature = "phase9-service")]
    if args.first().is_some_and(|arg| arg == "shape-pool") {
        shape_pool::run(&args[1..]);
        return;
    }
    if args.first().is_some_and(|arg| arg == "online") {
        online::run(&args[1..]);
        return;
    }
    if args.first().is_some_and(|arg| arg == "editor") {
        editor::run(&args[1..]);
        return;
    }
    if args.first().is_some_and(|arg| matches!(arg.as_str(), "editor-online" | "editor-online-original")) {
        editor::run_online(&args[1..], args[0] == "editor-online-original");
        return;
    }
    assert_eq!(
        args.len(),
        4,
        "usage: java-rewrite WORKLOAD RULES ENGINE OUTPUT"
    );
    let started = Instant::now();
    let mut engine = Engine::new(&args[2]);
    let output = Path::new(&args[3]);
    fs::create_dir_all(output).unwrap();
    let workload = Workload::read(Path::new(&args[0]));
    let input_seconds = started.elapsed().as_secs_f64();
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let started = Instant::now();
    let (symbols, parse, index) = engine.index(&language, &workload.sources);
    let (index_nodes, index_records) = engine.sizes();
    fs::write(output.join("build.tsv"), format!(
        "input_s\tbuild_s\tparse_s\tindex_s\tnames\tedge_labels\tindex_nodes\tindex_records\n{input_seconds:.9}\t{:.9}\t{:.9}\t{:.9}\t{}\t{}\t{index_nodes}\t{index_records}\n",
        started.elapsed().as_secs_f64(), parse.as_secs_f64(), index.as_secs_f64(), symbols.names.len(), symbols.labels.len(),
    )).unwrap();
    let mut episodes = BufWriter::new(fs::File::create(output.join("episodes.tsv")).unwrap());
    let mut ranges = BufWriter::new(fs::File::create(output.join("signed.tsv")).unwrap());
    let mut history = BufWriter::new(fs::File::create(output.join("history.tsv")).unwrap());
    writeln!(
        episodes,
        "episode\trule\tedit\tcompile_s\tdifference_s\twrite_s\tremoved\tadded\tmemo_entries\tsuffix_hits\tsuffix_payload_bytes\tplan_payload_bytes\tretained_hits\tretained_plan_bytes"
    )
    .unwrap();
    writeln!(history, "episode\tcommit\tremoved\tadded").unwrap();
    let mut previous = Selector::empty(symbols.labels.len());
    let mut reference_ranges = Rc::new(if matches!(&engine, Engine::Oracle(_)) {
        vec![BTreeSet::new(); workload.sources.len()]
    } else {
        Vec::new()
    });
    let mut native_cache = HashMap::new();
    let mut previous_name = None;
    for (episode, path) in rules(Path::new(&args[1])).into_iter().enumerate() {
        let start = Instant::now();
        let source = fs::read_to_string(&path).unwrap();
        let rule = Rule::parse(&source, &language);
        let current = rule.compile(&symbols.names, &symbols.labels);
        let edit = match &previous_name {
            None => "initial",
            Some(name)
                if name == &rule.name
                    && previous.negated != current.negated
                    && previous.ancestor == current.ancestor
                    && previous.edges == current.edges =>
            {
                "polarity"
            }
            Some(name) if name == &rule.name => "context",
            Some(_) => "anchor",
        };
        let reference = matches!(&engine, Engine::Oracle(_))
            .then(|| ReferenceQuery::compile(&source, &language, &rule));
        let compile = start.elapsed().as_secs_f64();
        let start = Instant::now();
        let (delta, states) = match &mut engine {
            Engine::Dag(index) => index.delta(&previous, &current),
            Engine::Factored(index) => index.delta(&previous, &current, &symbols.labels),
            Engine::Paths(index) => index.delta(&previous, &current),
            Engine::CachedPaths(index) => index.delta(&previous, &current),
            Engine::Oracle(trees) => {
                let compute = || {
                    Rc::new(oracle_matches(
                        trees,
                        &workload.sources,
                        reference.as_ref().unwrap(),
                    ))
                };
                let next = if args[2] == "oracle-cached" {
                    native_cache
                        .entry(path.clone())
                        .or_insert_with(compute)
                        .clone()
                } else {
                    compute()
                };
                let delta = oracle_delta(&reference_ranges, &next);
                reference_ranges = next;
                (delta, 0)
            }
        };
        let difference = start.elapsed().as_secs_f64();
        let start = Instant::now();
        write_delta(&mut ranges, episode, &delta).unwrap();
        write_history(&mut history, episode, &workload, &delta).unwrap();
        ranges.flush().unwrap();
        history.flush().unwrap();
        let write = start.elapsed().as_secs_f64();
        let removed = delta.iter().map(|row| row.0.len()).sum::<usize>();
        let added = delta.iter().map(|row| row.1.len()).sum::<usize>();
        let (hits, bytes) = engine.suffix_usage();
        let plan = engine.plan_payload_bytes();
        let (retained_hits, retained_bytes) = engine.retained_usage();
        writeln!(episodes, "{episode}\t{}\t{edit}\t{compile:.9}\t{difference:.9}\t{write:.9}\t{removed}\t{added}\t{states}\t{hits}\t{bytes}\t{plan}\t{retained_hits}\t{retained_bytes}",
                path.file_name().unwrap().to_string_lossy()).unwrap();
        previous = current;
        previous_name = Some(rule.name);
    }
}
