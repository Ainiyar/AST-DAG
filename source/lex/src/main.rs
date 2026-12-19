mod dag;
mod workload;

use std::{
    env,
    fs::{self, File},
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use dag::{Changes, Dag, Occurrence, Range, Rule, diff_ranges};
use streaming_iterator::StreamingIterator;
use tree_sitter::{Language, Node, Parser, Query, QueryCursor, Tree};
use workload::{Workload, edit};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Engine {
    Dag,
    Paired,
    Buckets,
    TreeSitter,
}

impl Engine {
    fn from(value: &str) -> Self {
        match value {
            "dag" => Self::Dag,
            "paired" => Self::Paired,
            "buckets" => Self::Buckets,
            "tsq" => Self::TreeSitter,
            _ => panic!("Unknown engine {value}"),
        }
    }
}

struct Imported {
    tree: Option<Tree>,
    root: Option<Occurrence>,
    anchor: Option<Vec<Range>>,
    restricted: Option<Vec<Range>>,
    outside: Option<Vec<Range>>,
}

#[derive(Default)]
struct Timing {
    compile: Duration,
    parse: Duration,
    index: Duration,
    delta: Duration,
    query_reparse: Duration,
    write: Duration,
    parsed_blobs: usize,
}

impl Timing {
    const HEADER: &str =
        "phase\tcompile_s\tparse_s\tindex_s\tdelta_s\tquery_reparse_s\twrite_s\tblobs\twall_s";

    fn row(&self, phase: &str, wall: Duration) -> String {
        format!(
            "{phase}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{}\t{:.9}",
            self.compile.as_secs_f64(),
            self.parse.as_secs_f64(),
            self.index.as_secs_f64(),
            self.delta.as_secs_f64(),
            self.query_reparse.as_secs_f64(),
            self.write.as_secs_f64(),
            self.parsed_blobs,
            wall.as_secs_f64()
        )
    }
}

fn search<'tree>(query: &Query, tree: &'tree Tree, source: &[u8]) -> Vec<Node<'tree>> {
    let hit = query
        .capture_index_for_name("hit")
        .expect("query capture @hit");
    let mut cursor = QueryCursor::new();
    let mut matches = cursor.matches(query, tree.root_node(), source);
    let mut nodes = Vec::new();
    while let Some(record) = matches.next() {
        nodes.extend(
            record
                .captures
                .iter()
                .filter(|entry| entry.index == hit)
                .map(|entry| entry.node),
        );
    }
    nodes.sort_unstable_by_key(|node| (node.start_byte(), node.end_byte()));
    nodes.dedup_by_key(|node| (node.start_byte(), node.end_byte()));
    nodes
}

fn rank(node: Node<'_>) -> Range {
    (node.start_byte(), node.end_byte())
}

fn directly_in_loop(node: Node<'_>) -> bool {
    let Some(statement) = node.parent().filter(|n| n.kind() == "expression_statement") else {
        return false;
    };
    let Some(block) = statement.parent().filter(|n| n.kind() == "block") else {
        return false;
    };
    block.parent().is_some_and(|parent| {
        parent.kind() == "for_statement" && parent.child_by_field_name("body") == Some(block)
    })
}

struct Replay<'a> {
    engine: Engine,
    language: Language,
    sources: &'a [Vec<u8>],
    parser: Parser,
    anchor: Query,
    restricted: Option<Query>,
    graph: Dag,
    imported: Vec<Option<Imported>>,
    timing: Timing,
}

impl<'a> Replay<'a> {
    fn new(engine: Engine, sources: &'a [Vec<u8>], anchor: &str) -> Self {
        let start = Instant::now();
        let language: Language = tree_sitter_java::LANGUAGE.into();
        let mut parser = Parser::new();
        parser.set_language(&language).unwrap();
        let anchor = Query::new(&language, anchor).unwrap();
        Self {
            engine,
            language,
            sources,
            parser,
            anchor,
            restricted: None,
            graph: Dag::new(engine == Engine::Dag),
            imported: (0..sources.len()).map(|_| None).collect(),
            timing: Timing {
                compile: start.elapsed(),
                ..Timing::default()
            },
        }
    }

    fn prepare(&mut self, rule: Rule, restricted: &str) {
        if rule != Rule::Anchor && self.engine == Engine::TreeSitter && self.restricted.is_none() {
            let start = Instant::now();
            self.restricted = Some(Query::new(&self.language, restricted).unwrap());
            self.timing.compile += start.elapsed();
        }
    }

    fn import(&mut self, id: usize, previous: Option<usize>) {
        if self.imported[id].is_some() {
            return;
        }
        let start = Instant::now();
        let source = &self.sources[id];
        let preceding = previous.and_then(|parent| {
            let mut tree = self.imported[parent].as_ref()?.tree.clone()?;
            tree.edit(&edit(&self.sources[parent], source));
            Some(tree)
        });
        let tree = self.parser.parse(source, preceding.as_ref()).unwrap();
        self.timing.parse += start.elapsed();
        self.timing.parsed_blobs += 1;

        let start = Instant::now();
        let mut root = None;
        let mut anchor = None;
        let mut restricted = None;
        let mut outside = None;
        match self.engine {
            Engine::Dag | Engine::Paired => {
                root = self
                    .graph
                    .import(tree.root_node(), search(&self.anchor, &tree, source));
            }
            Engine::Buckets => {
                let hits = search(&self.anchor, &tree, source);
                let (mut inside, mut beyond) = (Vec::new(), Vec::new());
                for &node in &hits {
                    let bucket = if directly_in_loop(node) {
                        &mut inside
                    } else {
                        &mut beyond
                    };
                    bucket.push(rank(node));
                }
                restricted = Some(inside);
                outside = Some(beyond);
                anchor = Some(hits.into_iter().map(rank).collect());
            }
            Engine::TreeSitter => {}
        }
        self.imported[id] = Some(Imported {
            tree: Some(tree),
            root,
            anchor,
            restricted,
            outside,
        });
        self.timing.index += start.elapsed();
    }

    fn ensure(&mut self, id: Option<usize>, rule: Rule) {
        let Some(id) = id else {
            return;
        };
        if rule == Rule::Outside {
            if self.imported[id].as_ref().unwrap().outside.is_none() {
                self.ensure(Some(id), Rule::Anchor);
                self.ensure(Some(id), Rule::Loop);
                let file = self.imported[id].as_mut().unwrap();
                file.outside = Some(
                    diff_ranges(
                        file.anchor.as_deref().unwrap(),
                        file.restricted.as_deref().unwrap(),
                    )
                    .removed,
                );
            }
            return;
        }
        let file = self.imported[id].as_mut().unwrap();
        let (projected, query) = match rule {
            Rule::Anchor => (&mut file.anchor, &self.anchor),
            Rule::Loop => (&mut file.restricted, self.restricted.as_ref().unwrap()),
            Rule::Outside => unreachable!(),
        };
        if projected.is_none() {
            let mut temporary = None;
            let tree = if let Some(tree) = &file.tree {
                tree
            } else {
                let start = Instant::now();
                let tree = temporary.insert(self.parser.parse(&self.sources[id], None).unwrap());
                self.timing.query_reparse += start.elapsed();
                tree
            };
            *projected = Some(
                search(query, tree, &self.sources[id])
                    .into_iter()
                    .map(rank)
                    .collect(),
            );
        }
    }

    fn ranges(&self, id: Option<usize>, rule: Rule) -> &[Range] {
        id.map_or(&[], |id| {
            let file = self.imported[id].as_ref().unwrap();
            match rule {
                Rule::Anchor => file.anchor.as_deref().unwrap(),
                Rule::Loop => file.restricted.as_deref().unwrap(),
                Rule::Outside => file.outside.as_deref().unwrap(),
            }
        })
    }

    fn delta(
        &mut self,
        before: Option<usize>,
        after: Option<usize>,
        from: Rule,
        to: Rule,
    ) -> Changes {
        if before == after && from == to {
            return Changes::default();
        }
        if matches!(self.engine, Engine::Dag | Engine::Paired) {
            let graph_root = |id: usize| self.imported[id].as_ref().unwrap().root;
            return self.graph.delta(
                before.and_then(graph_root),
                after.and_then(graph_root),
                from,
                to,
            );
        }
        // A stable file and a complementary edit need only the changed bucket.
        if before == after {
            let selected = match (from, to) {
                (Rule::Anchor, Rule::Outside) => Some((Rule::Loop, false)),
                (Rule::Outside, Rule::Anchor) => Some((Rule::Loop, true)),
                (Rule::Anchor, Rule::Loop) if self.engine == Engine::Buckets => {
                    Some((Rule::Outside, false))
                }
                (Rule::Loop, Rule::Anchor) if self.engine == Engine::Buckets => {
                    Some((Rule::Outside, true))
                }
                _ => None,
            };
            if let Some((rule, added)) = selected {
                if self.engine == Engine::TreeSitter {
                    self.ensure(before, rule);
                }
                let ranges = self.ranges(before, rule).to_vec();
                return if added {
                    Changes {
                        added: ranges,
                        removed: Vec::new(),
                    }
                } else {
                    Changes {
                        added: Vec::new(),
                        removed: ranges,
                    }
                };
            }
        }
        if self.engine == Engine::TreeSitter {
            self.ensure(before, from);
            self.ensure(after, to);
        }
        diff_ranges(self.ranges(before, from), self.ranges(after, to))
    }
}

fn emit(visible: &mut impl Write, file: usize, delta: &Changes) -> std::io::Result<()> {
    for &(start, end) in &delta.removed {
        writeln!(visible, "-\t{file}\t{start}\t{end}")?;
    }
    for &(start, end) in &delta.added {
        writeln!(visible, "+\t{file}\t{start}\t{end}")?;
    }
    Ok(())
}

fn run(
    mut replay: Replay<'_>,
    work: &Workload,
    period: usize,
    edited_rule: Rule,
    expire_trees: bool,
    restricted: &str,
    output: &Path,
) {
    let mut metrics = BufWriter::new(File::create(output.join("stages.tsv")).unwrap());
    let mut visible = BufWriter::new(File::create(output.join("signed.tsv")).unwrap());
    let mut by_commit = BufWriter::new(File::create(output.join("updates.tsv")).unwrap());
    writeln!(metrics, "{}", Timing::HEADER).unwrap();
    writeln!(by_commit, "commit\tchanged_files\trule_edited\twall_s").unwrap();
    let mut active = vec![None; work.files];
    let mut history = Vec::new();
    let mut previous_rule = Rule::Anchor;
    let mut live_paths = vec![0usize; work.sources.len()];
    let start = Instant::now();
    for (step, revision) in work.versions.iter().enumerate() {
        let begin = Instant::now();
        let rule = if period != 0 && (step / period) % 2 != 0 {
            edited_rule
        } else {
            Rule::Anchor
        };
        replay.prepare(rule, restricted);
        let expired = if expire_trees {
            let mut expired = Vec::new();
            for &(file, source) in &revision.updates {
                if let Some(old) = active[file] {
                    live_paths[old] -= 1;
                    if live_paths[old] == 0 {
                        expired.push(old);
                    }
                }
                if let Some(source) = source {
                    live_paths[source] += 1;
                }
            }
            expired
        } else {
            Vec::new()
        };
        for &(file, source) in &revision.updates {
            if let Some(source) = source {
                replay.import(source, active[file]);
            }
        }
        let edited = previous_rule != rule;
        let reparse_before = replay.timing.query_reparse;
        let deltas = if edited {
            let mut next = active.clone();
            for &(file, source) in &revision.updates {
                next[file] = source;
            }
            let timer = Instant::now();
            let deltas = active
                .iter()
                .zip(&next)
                .enumerate()
                .filter_map(|(file, (&old, &new))| {
                    (old.is_some() || new.is_some())
                        .then(|| (file, replay.delta(old, new, previous_rule, rule)))
                })
                .collect::<Vec<_>>();
            replay.timing.delta += timer.elapsed() - (replay.timing.query_reparse - reparse_before);
            active = next;
            deltas
        } else {
            let timer = Instant::now();
            let deltas = revision
                .updates
                .iter()
                .map(|&(file, source)| {
                    let delta = replay.delta(active[file], source, rule, rule);
                    active[file] = source;
                    (file, delta)
                })
                .collect::<Vec<_>>();
            replay.timing.delta += timer.elapsed() - (replay.timing.query_reparse - reparse_before);
            deltas
        };
        if !expired.is_empty() {
            let timer = Instant::now();
            for old in expired {
                if live_paths[old] == 0 {
                    replay.imported[old].as_mut().unwrap().tree = None;
                }
            }
            replay.timing.index += timer.elapsed();
        }
        let timer = Instant::now();
        writeln!(visible, "C\t{}\t{rule:?}", revision.commit).unwrap();
        for (file, delta) in &deltas {
            emit(&mut visible, *file, delta).unwrap();
        }
        replay.timing.write += timer.elapsed();
        writeln!(
            by_commit,
            "{}\t{}\t{}\t{:.9}",
            revision.commit,
            revision.updates.len(),
            usize::from(edited),
            begin.elapsed().as_secs_f64()
        )
        .unwrap();
        previous_rule = rule;
        if period == 0 {
            history.push(active.clone());
        }
    }
    writeln!(
        metrics,
        "{}",
        replay.timing.row("code_history", start.elapsed())
    )
    .unwrap();
    if period == 0 {
        let start = Instant::now();
        replay.timing = Timing::default();
        replay.prepare(edited_rule, restricted);
        let timer = Instant::now();
        let edits: Vec<_> = (0..work.sources.len())
            .map(|id| replay.delta(Some(id), Some(id), Rule::Anchor, edited_rule))
            .collect();
        replay.timing.delta += timer.elapsed() - replay.timing.query_reparse;
        let timer = Instant::now();
        for (revision, files) in work.versions.iter().zip(history) {
            writeln!(visible, "Q\t{}\t{edited_rule:?}", revision.commit).unwrap();
            for (file, source) in files.into_iter().enumerate() {
                if let Some(source) = source {
                    emit(&mut visible, file, &edits[source]).unwrap();
                }
            }
        }
        replay.timing.write += timer.elapsed();
        writeln!(
            metrics,
            "{}",
            replay.timing.row("query_edit", start.elapsed())
        )
        .unwrap();
    }
    let (nodes, edges, summaries) = replay.graph.statistics();
    let trees = replay
        .imported
        .iter()
        .flatten()
        .filter(|blob| blob.tree.is_some())
        .count();
    writeln!(
        metrics,
        "# projected_nodes={nodes}\tedges={edges}\tvisited_summary_slots={summaries}\tretained_trees={trees}"
    )
    .unwrap();
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    assert!(
        (6..=8).contains(&args.len()),
        "usage: java-replay INPUT ANCHOR.scm LOOP.scm ENGINE PERIOD OUTPUT [loop|outside] [all|active]"
    );
    let edited_rule = match args.get(6).map(String::as_str).unwrap_or("loop") {
        "loop" => Rule::Loop,
        "outside" => Rule::Outside,
        other => panic!("Unknown rule edit {other}"),
    };
    let expire_trees = match args.get(7).map(String::as_str).unwrap_or("all") {
        "all" => false,
        "active" => true,
        other => panic!("Unknown tree retention policy {other}"),
    };
    let output = PathBuf::from(&args[5]);
    fs::create_dir_all(&output).unwrap();
    let start = Instant::now();
    let work = Workload::read(Path::new(&args[0]));
    let anchor = fs::read_to_string(&args[1]).unwrap();
    let restricted = fs::read_to_string(&args[2]).unwrap();
    fs::write(
        output.join("input_seconds.txt"),
        format!("{:.9}\n", start.elapsed().as_secs_f64()),
    )
    .unwrap();
    let replay = Replay::new(Engine::from(&args[3]), &work.sources, &anchor);
    run(
        replay,
        &work,
        args[4].parse().unwrap(),
        edited_rule,
        expire_trees,
        &restricted,
        &output,
    );
}
