//! A single-process history service with identical LRU policy across index representations.

use std::{
    collections::HashMap,
    fs::File,
    io::{BufWriter, Write},
    path::PathBuf,
};

use crate::service_memory as memory;

use super::*;

#[path = "overlay.rs"]
mod overlay;
use overlay::{Hysteresis, Overlay, Quote};
#[path = "spe_lite.rs"]
mod spe_lite;
#[path = "spe_equivalence.rs"]
mod spe_equivalence;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Representation {
    Dag,
    Paths,
    PathsPushdown,
    Lite,
    Lite2,
    Native,
    NativeCached,
}

impl Representation {
    fn local_depth(self) -> Option<usize> {
        match self {
            Self::Lite => Some(1),
            Self::Lite2 => Some(2),
            _ => None,
        }
    }

    fn parse(value: &str) -> Self {
        match value {
            "dag" | "dag-phase17-original" | "dag-phase17-sliced" | "dag-phase17-paired" => {
                Self::Dag
            }
            "compact-paths" => Self::Paths,
            "lite-spe" => Self::Lite,
            "lite2-spe" => Self::Lite2,
            "compact-paths-phase10"
            | "compact-paths-phase17-original"
            | "compact-paths-phase17-sliced"
            | "compact-paths-phase17-paired" => Self::PathsPushdown,
            "oracle" | "oracle-phase17-original" => Self::Native,
            "native-phase17-cached" | "native-phase17-sliced" => Self::NativeCached,
            _ => panic!("Unknown representation {value}"),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Dag => "dag",
            Self::Paths => "compact-paths",
            Self::Lite => "lite-spe",
            Self::Lite2 => "lite2-spe",
            Self::PathsPushdown => "compact-paths-phase10",
            Self::Native => "oracle",
            Self::NativeCached => "native-phase17-cached",
        }
    }

    fn engine(self, input: &Path, language: &Language, plan: GraphPlan) -> Engine {
        match self {
            Self::Dag => {
                let mut graph = Factored::budget(8 * 1024 * 1024);
                if plan.pushdown() {
                    graph.enable_branch_lru(4 * 1024 * 1024);
                }
                Engine::Graph(graph, plan)
            }
            Self::Paths | Self::PathsPushdown => {
                let mut paths = CachedPaths::new(8 * 1024 * 1024);
                paths.index.compact_occurrences = true;
                paths.index.literal_files =
                    (self == Self::PathsPushdown).then(LiteralFiles::default);
                Engine::Prefix(paths, true)
            }
            Self::Lite | Self::Lite2 => Engine::Native(NativeTrees::default(), false),
            Self::Native => Engine::Native(NativeTrees::streaming(input, language), false),
            Self::NativeCached => Engine::Native(NativeTrees::default(), false),
        }
    }
}

#[derive(Default)]
struct Costs {
    parse: Duration,
    build: Duration,
    load: Duration,
    compile: Duration,
    matched: Duration,
    subtract: Duration,
    guard_candidate_files: usize,
    lexical_file_skips: usize,
    shared_fallback_parses: usize,
    fallback_parses: usize,
    fallback_endpoints: usize,
    build_parses: usize,
    native_parses: usize,
    old_keys: usize,
    new_keys: usize,
    empty_native_endpoints: usize,
}

struct IndexedEndpoint {
    rows: Matches,
    names: CaptureNames,
    included: Option<BTreeSet<u32>>,
    fallback: Option<Box<NativeFallback>>,
}

struct Image {
    engine: Engine,
    symbols: Symbols,
    sources: Vec<Vec<u8>>,
    lite: Option<spe_lite::Index>,
}

impl Image {
    fn build(
        input: &Path,
        language: &Language,
        mode: Representation,
        ordered: bool,
        plan: GraphPlan,
        costs: &mut Costs,
    ) -> Self {
        let start = Instant::now();
        let corpus = Workload::read_with_sources(input, mode != Representation::Native);
        costs.load += start.elapsed();
        let mut engine = mode.engine(input, language, plan);
        engine.enable_ordered_children(ordered);
        let mut parser = Parser::new();
        parser.set_language(language).unwrap();
        let mut symbols = Symbols::default();
        let mut lite = mode.local_depth().map(|depth| spe_lite::Index::new(depth == 2, language));
        if mode == Representation::Native
            && let Engine::Native(trees, _) = &mut engine
        {
            let heads = corpus.head_blobs();
            costs.build_parses += heads.len();
            trees.read_head(&heads);
            let stages = std::mem::take(&mut trees.stages);
            costs.parse += stages.parse;
            costs.load += stages.load;
        } else {
            for (blob, source) in corpus.sources.iter().enumerate() {
                let start = Instant::now();
                let tree = parser.parse(source, None).unwrap();
                costs.build_parses += 1;
                costs.parse += start.elapsed();
                let start = Instant::now();
                if let Some(index) = &mut lite {
                    index.add(blob, &tree);
                } else {
                    engine.import(tree, &mut symbols);
                }
                costs.build += start.elapsed();
            }
        }
        let start = Instant::now();
        engine.finish();
        if let Some(index) = &mut lite {
            index.finish();
        }
        costs.build += start.elapsed();
        Self {
            engine,
            symbols,
            sources: corpus.sources,
            lite,
        }
    }

    fn query(
        &mut self,
        rule: &Path,
        language: &Language,
        epoch: usize,
        costs: &mut Costs,
        overlay: Option<&Overlay>,
    ) -> (Matches, CaptureNames) {
        self.query_contract(rule, language, epoch, costs, overlay, false, None)
    }

    fn query_contract(
        &mut self,
        rule: &Path,
        language: &Language,
        epoch: usize,
        costs: &mut Costs,
        overlay: Option<&Overlay>,
        original: bool,
        capture_scope: Option<&BTreeSet<&str>>,
    ) -> (Matches, CaptureNames) {
        let mut names = CaptureNames::default();
        if let Engine::Graph(graph, _) = &mut self.engine {
            graph.begin_rule_epoch(epoch);
        }
        let start = Instant::now();
        let query =
            self.engine
                .compile_contract(rule, language, &self.symbols, &mut names, original);
        let included = capture_scope.map(|scope| {
            scope
                .iter()
                .filter_map(|name| names.ids.get(*name).copied())
                .collect()
        });
        let policy = ProjectionPolicy::parse(&optional_arms(rule, "project.tsv"), &names);
        costs.compile += start.elapsed();
        let start = Instant::now();
        let mut native = NativeStages::default();
        let result = if let Some(overlay) = overlay {
            let rows = overlay.select(&query, &self.sources);
            let projection = Instant::now();
            let result = policy.project(rows);
            native.projection += projection.elapsed();
            result
        } else {
            let nodes: Vec<_> = (0..self.sources.len()).collect();
            let sources: Vec<_> = self.sources.iter().map(Vec::as_slice).collect();
            self.engine.select_findings(
                &query,
                &self.symbols,
                &nodes,
                &sources,
                &policy,
                &names,
                included.as_ref(),
                &mut native,
            )
        };
        costs.matched += start.elapsed().saturating_sub(
            native.parse + native.load + native.filtered_compile + native.projection,
        );
        costs.parse += native.parse;
        costs.load += native.load;
        costs.compile += native.filtered_compile;
        costs.subtract += native.projection;
        costs.guard_candidate_files += native.guard_candidate_files;
        costs.lexical_file_skips += native.lexical_file_skips;
        (result, names)
    }

    fn indexed_endpoint(
        &mut self,
        rule: &Path,
        language: &Language,
        capture_scope: Option<&BTreeSet<&str>>,
        epoch: usize,
        costs: &mut Costs,
    ) -> IndexedEndpoint {
        if let Engine::Graph(graph, _) = &mut self.engine {
            graph.begin_rule_epoch(epoch);
        }
        let started = Instant::now();
        let mut names = CaptureNames::default();
        let mut query =
            self.engine
                .compile_contract(rule, language, &self.symbols, &mut names, true);
        let Compiled::Indexed(_, _, fallback) = &mut query else {
            unreachable!()
        };
        let fallback = fallback.take();
        let included = capture_scope.map(|scope| {
            scope
                .iter()
                .filter_map(|name| names.ids.get(*name).copied())
                .collect()
        });
        costs.compile += started.elapsed();
        let sources: Vec<_> = self.sources.iter().map(Vec::as_slice).collect();
        let blobs: Vec<_> = (0..sources.len()).collect();
        let started = Instant::now();
        let mut native = NativeStages::default();
        let rows = self.engine.select(
            &query,
            &self.symbols,
            &blobs,
            &sources,
            included.as_ref(),
            &mut native,
        );
        costs.matched += started.elapsed();
        costs.lexical_file_skips += native.lexical_file_skips;
        IndexedEndpoint {
            rows,
            names,
            included,
            fallback,
        }
    }

    fn whole_endpoint(
        &self,
        rule: &Path,
        language: &Language,
        capture_scope: Option<&BTreeSet<&str>>,
        costs: &mut Costs,
    ) -> IndexedEndpoint {
        let start = Instant::now();
        let mut names = CaptureNames::default();
        let source = fs::read_to_string(rule.with_extension("scm")).unwrap();
        let query = Query::new(language, &source).unwrap();
        names.register(query.capture_names().iter().copied());
        let included = capture_scope.map(|scope| {
            scope.iter().filter_map(|name| names.ids.get(*name).copied()).collect()
        });
        let fallback = (query.pattern_count() != 0).then(|| {
            Box::new(NativeFallback {
                ids: query.capture_names().iter().map(|name| names.ids[*name]).collect(),
                query,
                language: language.clone(),
                complete: true,
                original_source: Some(source),
            })
        });
        let rows = vec![Vec::new(); self.sources.len()];
        costs.compile += start.elapsed();
        IndexedEndpoint { rows, names, included, fallback }
    }

    fn pair_with_shared_fallback(
        &mut self,
        before: &Path,
        after: &Path,
        language: &Language,
        capture_scope: Option<&BTreeSet<&str>>,
        epoch: usize,
        costs: &mut Costs,
        lite_plans: Option<[Option<spe_lite::Plan>; 2]>,
        force_whole: bool,
    ) -> ((Matches, CaptureNames), (Matches, CaptureNames)) {
        let [mut left, mut right] = if let Some([left, right]) = lite_plans {
            [(before, left), (after, right)].map(|(rule, plan)| {
                if let Some(plan) = plan {
                    let started = Instant::now();
                    let (rows, names) = self.lite.as_ref().unwrap().endpoint(plan, self.sources.len(), capture_scope);
                    costs.matched += started.elapsed();
                    IndexedEndpoint { rows, names, included: None, fallback: None }
                } else {
                    self.whole_endpoint(rule, language, capture_scope, costs)
                }
            })
        } else if force_whole {
            [self.whole_endpoint(before, language, capture_scope, costs),
             self.whole_endpoint(after, language, capture_scope, costs)]
        } else {
            [self.indexed_endpoint(before, language, capture_scope, epoch, costs),
             self.indexed_endpoint(after, language, capture_scope, epoch, costs)]
        };
        costs.fallback_endpoints = usize::from(left.fallback.is_some()) + usize::from(right.fallback.is_some());
        if costs.fallback_endpoints != 0 {
            let mut parser = Parser::new();
            parser.set_language(language).unwrap();
            let mut cursor = QueryCursor::new();
            for (blob, bytes) in self.sources.iter().enumerate() {
                let started = Instant::now();
                let tree = parser.parse(bytes, None).unwrap();
                costs.parse += started.elapsed();
                costs.fallback_parses += 1;
                costs.shared_fallback_parses +=
                    usize::from(left.fallback.is_some() && right.fallback.is_some());
                let started = Instant::now();
                for endpoint in [&mut left, &mut right] {
                    if let Some(fallback) = &endpoint.fallback {
                        let more = native_rows(
                            &mut cursor,
                            &fallback.query,
                            &fallback.ids,
                            &tree,
                            bytes,
                            endpoint.included.as_ref(),
                            true,
                        );
                        let output = &mut endpoint.rows[blob];
                        output.extend(more);
                        output.sort_unstable();
                        output.dedup();
                    }
                }
                costs.matched += started.elapsed();
            }
        }
        ((left.rows, left.names), (right.rows, right.names))
    }

    fn native_pair(
        &mut self,
        rules: [&Path; 2],
        language: &Language,
        capture_scope: Option<&BTreeSet<&str>>,
        costs: &mut Costs,
        skip_empty: bool,
        mut emit: impl FnMut(usize, SignedRows<'_>, SignedRows<'_>),
    ) {
        let Engine::Native(trees, _) = &mut self.engine else {
            unreachable!()
        };
        let started = Instant::now();
        let mut names = CaptureNames::default();
        let programs = rules.map(|rule| NativeProgram::read(rule, language, &mut names, false));
        let included: Option<BTreeSet<u32>> = capture_scope.map(|scope| {
            scope.iter().filter_map(|name| names.ids.get(*name).copied()).collect()
        });
        costs.compile += started.elapsed();
        let empty = programs.each_ref().map(|program| skip_empty && program.full.pattern_count() == 0);
        costs.empty_native_endpoints = empty.iter().filter(|&&value| value).count();
        if empty == [true, true] {
            return;
        }
        let mut cursor = QueryCursor::new();
        for (blob, bytes) in self.sources.iter().enumerate() {
            costs.native_parses += usize::from(trees.streamed.as_ref().is_some_and(|stream| !stream.head.contains_key(&blob)));
            let rows = trees.with_blob(blob, bytes, |tree, source| {
                let started = Instant::now();
                let mut read = |idx: usize| {
                    let query = &programs[idx];
                    if empty[idx] {
                        Vec::new()
                    } else {
                        native_rows(&mut cursor, &query.full, &query.ids, tree, source, included.as_ref(), true)
                    }
                };
                let rows = [read(0), read(1)];
                costs.matched += started.elapsed();
                rows
            });
            let started = Instant::now();
            let [left, right] = rows;
            costs.old_keys += left.len();
            costs.new_keys += right.len();
            let (removed, added) = named_delta(left, right, &names, &names);
            costs.subtract += started.elapsed();
            emit(blob, removed, added);
        }
        let stages = std::mem::take(&mut trees.stages);
        costs.parse += stages.parse;
        costs.load += stages.load;
    }

    fn build_overlay(&mut self, rule: &Path, language: &Language) -> Option<Overlay> {
        let mut names = CaptureNames::default();
        let query = self
            .engine
            .compile(rule, language, &self.symbols, &mut names);
        let policy = ProjectionPolicy::parse(&optional_arms(rule, "project.tsv"), &names);
        let blobs: Vec<_> = (0..self.sources.len()).collect();
        Overlay::build(
            &mut self.engine,
            &query,
            &self.symbols,
            &blobs,
            &self.sources,
            &policy,
        )
    }

    fn graph_counters(&self) -> (usize, usize) {
        match &self.engine {
            Engine::Graph(graph, _) => (graph.suffix_usage().0, graph.query_memo_entries()),
            _ => (0, 0),
        }
    }
}

struct Entry {
    image: Image,
    touched: usize,
    mode: Representation,
    overlays: HashMap<String, (Overlay, usize)>,
    controller: HashMap<String, Hysteresis>,
}

#[derive(Clone, Copy)]
struct Hint {
    peak: usize,
    query_scratch: usize,
}

type Hints = HashMap<(String, Representation), Hint>;
type Quotes = HashMap<(String, String), Quote>;

fn quotes(file: &Path) -> Quotes {
    fs::read_to_string(file.with_extension("overlay.tsv"))
        .unwrap()
        .lines()
        .skip(1)
        .map(|line| {
            let row: Vec<_> = line.split('\t').collect();
            let quote = Quote {
                buy_s: row[2].parse().unwrap(),
                rent_s: row[3].parse().unwrap(),
                alternative_s: row[4].parse().unwrap(),
                peak_bytes: row[5].parse().unwrap(),
                scratch_bytes: row[6].parse().unwrap(),
            };
            ((row[0].into(), row[1].into()), quote)
        })
        .collect()
}

fn paths(file: &Path) -> HashMap<String, PathBuf> {
    fs::read_to_string(file)
        .unwrap()
        .lines()
        .map(|row| {
            let (key, path) = row.split_once('\t').unwrap();
            (key.into(), path.into())
        })
        .collect()
}

fn hints(file: &Path) -> Hints {
    fs::read_to_string(file)
        .unwrap()
        .lines()
        .skip(1)
        .map(|line| {
            let row: Vec<_> = line.split('\t').collect();
            (
                (row[0].into(), Representation::parse(row[1])),
                Hint {
                    peak: row[3].parse().unwrap(),
                    query_scratch: row[4].parse().unwrap(),
                },
            )
        })
        .collect()
}

fn calibrate(
    repos: &HashMap<String, PathBuf>,
    schedule: &[PathBuf],
    language: &Language,
    ordered: bool,
    output: &Path,
    phase10: bool,
    fair_paths: bool,
) {
    let mut out = BufWriter::new(File::create(output).unwrap());
    writeln!(
        out,
        "shard\tindex\tretained_bytes\tpeak_bytes\tquery_scratch_bytes"
    )
    .unwrap();
    let mut quotes = phase10.then(|| {
        let mut writer =
            BufWriter::new(File::create(output.with_extension("overlay.tsv")).unwrap());
        writeln!(
            writer,
            "shard\trule\tbuy_s\trent_s\talternative_s\tpeak_bytes\tscratch_bytes"
        )
        .unwrap();
        writer
    });
    let mut keys: Vec<_> = repos.keys().collect();
    keys.sort_unstable();
    let modes = if fair_paths {
        &[
            Representation::Dag,
            Representation::Paths,
            Representation::PathsPushdown,
        ][..]
    } else {
        &[Representation::Dag, Representation::Paths][..]
    };
    for key in keys {
        for &mode in modes {
            let before = memory::live();
            memory::reset_peak();
            let plan = if phase10 {
                GraphPlan::PushdownLexical
            } else {
                GraphPlan::Guarded
            };
            let mut image = Image::build(
                &repos[key],
                language,
                mode,
                ordered,
                plan,
                &mut Costs::default(),
            );
            let build_peak = memory::peak().saturating_sub(before);
            let mut scratch = 0;
            for (episode, rule) in schedule.iter().enumerate() {
                let before_query = memory::live();
                memory::reset_peak();
                drop(image.query(rule, language, episode, &mut Costs::default(), None));
                scratch = scratch.max(memory::peak().saturating_sub(before_query));
            }
            let resident = memory::live().saturating_sub(before);
            let peak = build_peak.max(resident + scratch);
            writeln!(out, "{key}\t{}\t{resident}\t{peak}\t{scratch}", mode.name()).unwrap();
            out.flush().unwrap();
            if let (Some(quotes), Representation::Dag) = (&mut quotes, mode) {
                let mut unique = BTreeSet::new();
                for rule in schedule.iter().filter(|rule| unique.insert(rule.as_path())) {
                    let before = memory::live();
                    memory::reset_peak();
                    let start = Instant::now();
                    let Some(overlay) = image.build_overlay(rule, language) else {
                        continue;
                    };
                    let buy_s = start.elapsed().as_secs_f64();
                    let peak_bytes = memory::peak().saturating_sub(before);
                    let mut baseline = Vec::new();
                    let mut alternative = Vec::new();
                    let mut scratch_bytes = 0;
                    for trial in 0..3 {
                        let measure = |image: &mut Image, overlay| {
                            let start = Instant::now();
                            drop(image.query(
                                rule,
                                language,
                                trial,
                                &mut Costs::default(),
                                overlay,
                            ));
                            start.elapsed().as_secs_f64()
                        };
                        baseline.push(measure(&mut image, None));
                        let before_query = memory::live();
                        memory::reset_peak();
                        alternative.push(measure(&mut image, Some(&overlay)));
                        scratch_bytes =
                            scratch_bytes.max(memory::peak().saturating_sub(before_query));
                    }
                    baseline.sort_by(f64::total_cmp);
                    alternative.sort_by(f64::total_cmp);
                    let alt = alternative[1];
                    let rent = (baseline[1] - alt).max(0.0);
                    let name = rule.file_name().unwrap().to_string_lossy();
                    writeln!(quotes, "{key}\t{name}\t{buy_s:.9}\t{rent:.9}\t{alt:.9}\t{peak_bytes}\t{scratch_bytes}").unwrap();
                }
                quotes.flush().unwrap();
            }
        }
    }
}

fn route(
    rule: &Path,
    key: &str,
    current: Option<&Entry>,
    live: usize,
    capacity: usize,
    hints: &Hints,
) -> Representation {
    if has_ordered_children(rule) {
        return Representation::Dag;
    }
    let text = optional_arms(rule, "text.tsv");
    let routes = optional_arms(rule, "tsv");
    let guarded = routes
        .lines()
        .any(|line| line.rsplit('\t').next().is_some_and(|climb| climb != "0"));
    if guarded && text.is_empty() {
        return Representation::Dag;
    }
    let paths = hints[&(key.into(), Representation::Paths)];
    if current.is_some_and(|entry| entry.mode == Representation::Paths)
        || live + paths.peak <= capacity
    {
        Representation::Paths
    } else {
        Representation::Dag
    }
}

fn evict(pool: &mut HashMap<String, Entry>, protected: Option<&str>) -> bool {
    let victim = pool
        .iter()
        .filter(|(key, _)| protected != Some(key.as_str()))
        .min_by_key(|(_, entry)| entry.touched)
        .map(|(key, _)| key.clone());
    victim.is_some_and(|key| pool.remove(&key).is_some())
}

fn evict_overlay(pool: &mut HashMap<String, Entry>) -> bool {
    let victim = pool
        .iter()
        .flat_map(|(key, entry)| {
            entry
                .overlays
                .iter()
                .map(move |(rule, (_, touched))| (key, rule, touched))
        })
        .min_by_key(|&(key, rule, touched)| (touched, key, rule))
        .map(|(key, rule, _)| (key.clone(), rule.clone()));
    if let Some((key, rule)) = victim {
        let entry = pool.get_mut(&key).unwrap();
        entry.overlays.remove(&rule);
        entry.controller.remove(&rule);
        true
    } else {
        false
    }
}

pub fn run(args: &[String]) {
    run_contract(args, false);
}

pub fn run_delta(args: &[String]) {
    run_contract(args, true);
}

fn sort_named(rows: &mut [Capture], names: &CaptureNames) {
    rows.sort_unstable_by(|&(a, lo, hi), &(b, start, end)| {
        (&names.names[a as usize], lo, hi).cmp(&(&names.names[b as usize], start, end))
    });
}

type SignedRows<'a> = Vec<(&'a str, u32, u32)>;

fn named_delta<'a>(
    mut old: Vec<Capture>,
    mut new: Vec<Capture>,
    old_names: &'a CaptureNames,
    new_names: &'a CaptureNames,
) -> (SignedRows<'a>, SignedRows<'a>) {
    let decode = |(name, lo, hi), names: &'a CaptureNames| (&*names.names[name as usize], lo, hi);
    sort_named(&mut old, old_names);
    sort_named(&mut new, new_names);
    let mut old = old.into_iter().map(|row| decode(row, old_names)).peekable();
    let mut new = new.into_iter().map(|row| decode(row, new_names)).peekable();
    let (mut removed, mut added) = (Vec::new(), Vec::new());
    while let (Some(a), Some(b)) = (old.peek(), new.peek()) {
        match a.cmp(b) {
            std::cmp::Ordering::Less => removed.push(old.next().unwrap()),
            std::cmp::Ordering::Greater => added.push(new.next().unwrap()),
            std::cmp::Ordering::Equal => {
                old.next();
                new.next();
            }
        }
    }
    removed.extend(old);
    added.extend(new);
    (removed, added)
}

fn write_delta(output: &mut impl Write, blob: usize, removed: SignedRows<'_>, added: SignedRows<'_>) {
    for (sign, rows) in [('-', removed), ('+', added)] {
        for (name, lo, hi) in rows {
            writeln!(output, "{sign}\t{blob}\t{name}\t{lo}\t{hi}").unwrap();
        }
    }
}

fn calibrate_original_delta(
    repos: &HashMap<String, PathBuf>,
    rules: &Path,
    requests: &Path,
    language: &Language,
    ordered: bool,
    output: &Path,
    modes: &[Representation],
    paired_native: bool,
) {
    let mut out = BufWriter::new(File::create(output).unwrap());
    writeln!(
        out,
        "shard\tindex\tretained_bytes\tpeak_bytes\tquery_scratch_bytes"
    )
    .unwrap();
    let mut pairs = std::collections::BTreeMap::<_, BTreeSet<_>>::new();
    let sequence = fs::read_to_string(requests).unwrap();
    for request in sequence.lines() {
        let (shard, pair) = request.split_once('\t').unwrap();
        let (old, new) = pair.split_once('\t').unwrap();
        pairs.entry(shard).or_default().insert((old, new));
    }
    for (key, pairs) in pairs {
        for &mode in modes {
            let before = memory::live();
            let before_rss = memory::resident_bytes().unwrap_or(0);
            memory::reset_peak();
            let mut image = Image::build(
                &repos[key],
                language,
                mode,
                ordered,
                GraphPlan::PushdownLexical,
                &mut Costs::default(),
            );
            let build_rss = memory::resident_bytes()
                .unwrap_or(0)
                .saturating_sub(before_rss);
            let build_peak = memory::peak().saturating_sub(before).max(build_rss);
            let mut scratch = 0;
            for (epoch, (old, new)) in pairs.iter().enumerate() {
                let before_query = memory::live();
                let before_query_rss = memory::resident_bytes().unwrap_or(0);
                memory::reset_peak();
                if let Some(depth) = mode.local_depth() {
                    let rules = [&rules.join(old), &rules.join(new)];
                    let plans = rules.map(|rule| spe_lite::Plan::read(rule, language, depth));
                    let (left, right) = image.pair_with_shared_fallback(
                        rules[0], rules[1], language, None, epoch, &mut Costs::default(), Some(plans), false,
                    );
                    std::hint::black_box((left, right));
                } else if paired_native {
                    image.native_pair(
                        [&rules.join(old), &rules.join(new)],
                        language,
                        None,
                        &mut Costs::default(),
                        true,
                        |_, removed, added| { std::hint::black_box((removed, added)); },
                    );
                } else {
                    let (before_rows, old_names) = image.query_contract(
                    &rules.join(old),
                    language,
                    epoch,
                    &mut Costs::default(),
                    None,
                    true,
                    None,
                );
                    let (after_rows, new_names) = image.query_contract(
                    &rules.join(new),
                    language,
                    epoch,
                    &mut Costs::default(),
                    None,
                    true,
                    None,
                );
                    scratch = scratch.max(memory::resident_bytes()
                    .unwrap_or(0)
                    .saturating_sub(before_query_rss));
                    for (a, b) in before_rows.into_iter().zip(after_rows) {
                        drop(named_delta(a, b, &old_names, &new_names));
                    }
                }
                let query_rss = memory::resident_bytes().unwrap_or(0).saturating_sub(before_query_rss);
                scratch = scratch
                    .max(memory::peak().saturating_sub(before_query))
                    .max(query_rss);
            }
            let retained = memory::live().saturating_sub(before).max(build_rss);
            let peak = build_peak.max(retained + scratch);
            writeln!(out, "{key}\t{}\t{retained}\t{peak}\t{scratch}", mode.name()).unwrap();
            out.flush().unwrap();
            drop(image);
            memory::release_free_pages();
        }
    }
}

fn run_contract(args: &[String], signed_only: bool) {
    assert_eq!(
        args.len(),
        7,
        "editor-service REPOSITORIES RULES REQUESTS METHOD BUDGET_MIB HINTS OUTPUT"
    );
    let repos = paths(Path::new(&args[0]));
    let rule_dir = Path::new(&args[1]);
    let schedule = rules(rule_dir);
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let ordered = signed_only || schedule.iter().any(|rule| has_ordered_children(rule));
    let calibration = match args[3].as_str() {
        "calibrate-phase17-original" => &[
            Representation::Dag, Representation::PathsPushdown, Representation::NativeCached,
        ][..],
        "calibrate-phase17-stream" => &[Representation::Native][..],
        "calibrate-phase17-native-paired" => &[Representation::NativeCached, Representation::Native][..],
        "calibrate-phase17-native-paired-cached" => &[Representation::NativeCached][..],
        "calibrate-phase17-native-paired-stream" => &[Representation::Native][..],
        "calibrate-spe-lite" => &[Representation::Lite][..],
        "calibrate-spe-lite2" => &[Representation::Lite2][..],
        _ => &[],
    };
    if signed_only && !calibration.is_empty() {
        calibrate_original_delta(
            &repos,
            rule_dir,
            Path::new(&args[2]),
            &language,
            ordered,
            Path::new(&args[6]),
            calibration,
            args[3].starts_with("calibrate-phase17-native-paired"),
        );
        return;
    }
    if matches!(
        args[3].as_str(),
        "calibrate" | "calibrate-phase10" | "calibrate-phase105"
    ) {
        calibrate(
            &repos,
            &schedule,
            &language,
            ordered,
            Path::new(&args[6]),
            args[3] != "calibrate",
            args[3] == "calibrate-phase105",
        );
        return;
    }
    let upgraded = args[3] == "hybrid-phase10";
    let skip_empty = matches!(args[3].as_str(), "native-spe" | "lite-spe" | "lite2-spe");
    let local_mode = match args[3].as_str() {
        "lite-spe" => Some(Representation::Lite),
        "lite2-spe" => Some(Representation::Lite2),
        _ => None,
    };
    let wants_lite = local_mode.is_some();
    let force_pair = std::env::var("ASTDAG_SPE_FORCE_PAIR").ok();
    let native_paired = matches!(args[3].as_str(), "native-phase17-budget-paired" | "native-spe");
    let shared_fallback = matches!(
        args[3].as_str(),
        "dag-phase17-paired" | "compact-paths-phase17-paired"
    );
    let sliced = shared_fallback || native_paired || wants_lite
        || matches!(
            args[3].as_str(),
            "dag-phase17-sliced"
                | "compact-paths-phase17-sliced"
                | "native-phase17-sliced"
                | "native-phase17-budget-sliced"
        );
    assert!(
        !sliced || signed_only,
        "affected captures require fixed-history signed evaluation"
    );
    let original = sliced
        || matches!(
            args[3].as_str(),
            "dag-phase17-original"
                | "compact-paths-phase17-original"
                | "oracle-phase17-original"
                | "native-phase17-cached"
                | "native-phase17-budget"
        );
    assert!(
        !signed_only || original,
        "signed service requires an original query mode"
    );
    let plan = match args[3].as_str() {
        "dag-phase10"
        | "hybrid-phase10"
        | "dag-phase17-original"
        | "dag-phase17-sliced"
        | "dag-phase17-paired" => GraphPlan::PushdownLexical,
        "dag-pushdown" => GraphPlan::Pushdown,
        _ => GraphPlan::Guarded,
    };
    let physical_budget = args[4].strip_prefix("rss:");
    let configured = physical_budget
        .unwrap_or(&args[4])
        .parse::<usize>()
        .unwrap()
        * 1024
        * 1024;
    let limit = if configured == 0 {
        usize::MAX
    } else {
        configured
    };
    let hints = if args[3] == "oracle" || (original && configured == 0) {
        Hints::new()
    } else {
        hints(Path::new(&args[5]))
    };
    let prices = if upgraded {
        quotes(Path::new(&args[5]))
    } else {
        Quotes::new()
    };
    let out = Path::new(&args[6]);
    fs::create_dir_all(out).unwrap();
    let mut signed = BufWriter::new(File::create(out.join("signed.tsv")).unwrap());
    let mut timeline = BufWriter::new(File::create(out.join("requests.tsv")).unwrap());
    writeln!(timeline, "request\tshard\trule\troute\thit\tevictions\treplacements\tresident_bytes\tpeak_tracked_bytes\tparse_s\tindex_s\tblob_load_s\tcompile_s\tmatch_s\tsubtract_s\twrite_s\twall_s\tsuffix_hits\tmemo_entries\tguard_candidate_files\tlexical_file_skips\toverlay_build_s\toverlay_bytes\toverlay_hits\toverlay_installs\toverlay_evictions\tregret_s\tquery_s\tbuy_quote_s\talternative_quote_s\tshared_fallback_parses\tfallback_parses\tfallback_endpoints\tbuild_parses\tnative_parses\told_scope_keys\tnew_scope_keys\tempty_native_endpoints\tlite_supported_endpoints\tstreamed\tlist_entries\tmatch_peak_extra\tmax_rows\tsparse").unwrap();
    let requests = fs::read_to_string(&args[2]).unwrap();
    let slice_source =
        (sliced || signed_only).then(|| fs::read_to_string(std::env::var_os("R2_NAMES").map(PathBuf::from).unwrap_or_else(|| rule_dir.join("affected_captures.tsv"))).unwrap());
    let slices: HashMap<_, _> = slice_source
        .as_deref()
        .into_iter()
        .flat_map(str::lines)
        .map(|line| {
            let mut fields = line.split('\t');
            let old = fields.next().unwrap();
            let new = fields.next().unwrap();
            let first = fields.next().unwrap();
            let second = fields.next().unwrap();
            let enabled = fields
                .next()
                .unwrap()
                .split(',')
                .filter(|label| !label.is_empty())
                .collect::<BTreeSet<_>>();
            ((old, new), (first, second, enabled))
        })
        .collect();
    let mut pool = HashMap::<String, Entry>::with_capacity(repos.len());
    let files = std::env::var_os("R5_FILES").is_some();
    let selective = std::env::var_os("R2_SELECT").is_some();
    let probe = std::env::var_os("R2_PROBE").is_some();
    let stream_blobs = std::env::var_os("R2_STREAM").is_some();
    let shortcut = sliced && std::env::var_os("ASTDAG_SPE_EQUIVALENCE").is_some();
    let mut equivalent = HashMap::new();
    let baseline = memory::live();
    for (epoch, request) in requests.lines().enumerate() {
        let (key, rule_request) = request.split_once('\t').unwrap();
        let (previous_name, name) = if signed_only {
            let (previous, next) = rule_request.split_once('\t').unwrap();
            (Some(previous), next)
        } else {
            (None, rule_request)
        };
        let rule = rule_dir.join(name);
        let start = Instant::now();
        let mut costs = Costs::default();
        if let Some(old) = previous_name.filter(|_| shortcut) {
            let checked = *equivalent.entry((old, name)).or_insert_with(||
                spe_equivalence::equivalent(&rule_dir.join(old), &rule, &language));
            if checked {
                writeln!(signed, "Q\t{epoch}\t{key}\t{rule_request}").unwrap();
                signed.flush().unwrap();
                let elapsed = format!("{:.9}", start.elapsed().as_secs_f64());
                let mut cols = vec!["0"; 44];
                let (epoch, resident) = (epoch.to_string(), memory::live().saturating_sub(baseline).to_string());
                cols[..4].copy_from_slice(&[&epoch, key, name, "equivalent"]);
                cols[7] = &resident;
                cols[8] = &resident;
                cols[12] = &elapsed;
                cols[16] = &elapsed;
                writeln!(timeline, "{}", cols.join("\t")).unwrap();
                timeline.flush().unwrap();
                continue;
            }
            costs.compile += start.elapsed();
        }
        let live = || memory::live().saturating_sub(baseline);
        let charged = || {
            if physical_budget.is_some() {
                live().max(memory::resident_bytes().unwrap_or_else(live))
            } else {
                live()
            }
        };
        let scope_plan = previous_name.and_then(|old| slices.get(&(old, name)));
        let selected = scope_plan.filter(|_| sliced);
        let allowed = selected.map(|(_, _, enabled)| enabled);
        let current_rule = selected.map_or(rule.clone(), |(_, second, _)| rule_dir.join(second));
        let previous_rule = previous_name
            .map(|previous| rule_dir.join(selected.map_or(previous, |(first, _, _)| first)));
        let mut lite_plans = local_mode.and_then(Representation::local_depth).map(|depth| {
            let started = Instant::now();
            let plans = [previous_rule.as_deref().unwrap(), &current_rule]
                .map(|rule| spe_lite::Plan::read(rule, &language, depth));
            costs.compile += started.elapsed();
            plans
        });
        let lite_supported = lite_plans.as_ref().map_or(0, |plans| plans.iter().flatten().count());
        let lite_has_work = lite_plans.as_ref().is_some_and(|plans|
            plans.iter().flatten().any(|plan| !plan.is_empty()));
        let resident = pool.get(key);
        let native_mode = || {
            let cached = hints.get(&(key.into(), Representation::NativeCached));
            if configured == 0 || cached.is_some_and(|hint| hint.peak.saturating_add(baseline) <= limit) {
                Representation::NativeCached
            } else {
                Representation::Native
            }
        };
        let mode = match args[3].as_str() {
            "hybrid" => route(&rule, key, resident, live(), limit, &hints),
            "hybrid-resident" => resident.map_or_else(
                || route(&rule, key, None, live(), limit, &hints),
                |entry| entry.mode,
            ),
            "dag-phase10" | "dag-pushdown" | "hybrid-phase10" => Representation::Dag,
            "native-phase17-budget" | "native-phase17-budget-sliced" | "native-phase17-budget-paired" | "native-spe" => native_mode(),
            "lite-spe" | "lite2-spe" => {
                let proposed = local_mode.unwrap();
                if lite_has_work || resident.is_some_and(|entry| entry.mode == proposed) {
                    proposed
                } else { native_mode() }
            }
            mode => Representation::parse(mode),
        };
        let mut evictions = 0;
        let mut overlay_evictions = 0;
        let replaced = pool.get(key).is_some_and(|item| item.mode != mode);
        if replaced {
            pool.remove(key);
        }
        let hit = pool.contains_key(key);
        let hint = hints.get(&(key.into(), mode)).copied().unwrap_or(Hint {
            peak: 0,
            query_scratch: 0,
        });
        let quote = prices.get(&(key.into(), name.into())).copied();
        let demand = |pool: &HashMap<String, Entry>| {
            if !hit {
                hint.peak
            } else if let Some(quote) = quote
                && pool[key].overlays.contains_key(name)
            {
                quote.scratch_bytes
            } else {
                hint.query_scratch
            }
        };
        if physical_budget.is_some() && !hit && charged().saturating_add(demand(&pool)) > limit {
            memory::release_free_pages();
        }
        while charged().saturating_add(demand(&pool)) > limit {
            if evict_overlay(&mut pool) {
                overlay_evictions += 1;
                if physical_budget.is_some() {
                    memory::release_free_pages();
                }
                continue;
            }
            if !evict(&mut pool, hit.then_some(key)) {
                let demand = demand(&pool);
                panic!(
                    "{} cannot fit {} MiB of tracked memory at {key}: demand {demand}, resident {}",
                    mode.name(),
                    limit / 1048576,
                    charged()
                );
            }
            evictions += 1;
            if physical_budget.is_some() {
                memory::release_free_pages();
            }
        }
        if replaced || evictions != 0 || overlay_evictions != 0 {
            memory::release_free_pages();
        }
        memory::reset_peak();
        let entry = pool.entry(key.into()).or_insert_with(|| Entry {
            image: Image::build(&repos[key], &language, mode, ordered, plan, &mut costs),
            touched: epoch,
            mode,
            overlays: HashMap::new(),
            controller: HashMap::new(),
        });
        entry.touched = epoch;
        let mut bought = false;
        let mut overlay_time = Duration::ZERO;
        if let Some(quote) = quote
            && hit
            && !entry.overlays.contains_key(name)
            && charged()
                .saturating_add(quote.peak_bytes)
                .saturating_add(quote.scratch_bytes)
                <= limit
            && entry
                .controller
                .entry(name.into())
                .or_default()
                .wants_overlay(quote)
        {
            let build = Instant::now();
            let overlay = entry.image.build_overlay(&rule, &language).unwrap();
            overlay_time = build.elapsed();
            entry.overlays.insert(name.into(), (overlay, epoch));
            bought = true;
        }
        let overlay = entry.overlays.get_mut(name).map(|(overlay, touched)| {
            *touched = epoch;
            &*overlay
        });
        let overlay_hit = overlay.is_some();
        let overlay_bytes = overlay.map_or(0, Overlay::retained_bytes);
        let before_match_peak = memory::peak();
        let before_match = memory::live();
        memory::reset_peak();
        let query_started = Instant::now();
        let mut sparse = false;
        if selective && stream_blobs && lite_supported != 2 && mode.local_depth().is_some() {
            let st=Instant::now();
            let paths=[previous_rule.as_deref().unwrap(), current_rule.as_path()];
            // Check literal residual equality. The other modes remain unchanged.
            if ["text.tsv","branches.tsv"].iter().all(|ext| paths.iter().all(|q| optional_arms(q,ext).trim().is_empty())) {
                let rest=paths.map(|q| optional_arms(q,"fallback.scm"));
                let lex = std::env::var("R5_LEX").unwrap_or_default();
                let same = rest[0] == rest[1] || (!lex.is_empty() &&
                    matches!((spe_equivalence::tokens(rest[0].as_bytes()),spe_equivalence::tokens(rest[1].as_bytes())),
                             (Some(x),Some(y)) if x==y));
                if !rest[0].trim().is_empty() && same && (lex!="E" ||
                   fs::read(paths[0].with_extension("tsv")).unwrap()==fs::read(paths[1].with_extension("tsv")).unwrap()) {
                    let pair=paths.map(|q| spe_lite::Plan::local_paths(q,&language,mode.local_depth().unwrap()));
                    if pair.iter().all(Option::is_some) {
                        sparse=true;
                        lite_plans=Some(pair);
                    }
                }
            }
            costs.compile += st.elapsed();
        }
        if files && mode.local_depth().is_some() {
            assert!(selective && probe && stream_blobs);
            if lite_supported==2 {sparse=true;}
            if !sparse {lite_plans=Some([None,None]);}
        }
        let streamed = stream_blobs && mode.local_depth().is_some() && (lite_supported == 2 || sparse);
        let mut visits = if mode.local_depth().is_some() && !(streamed && probe) {
            entry.image.lite.as_ref().unwrap().visits(lite_plans.as_ref().unwrap(), allowed, streamed)
        } else { 0 };
        let mut max_rows = 0usize;
        let mut native_write = Duration::ZERO;
        let result = if native_paired || (wants_lite && mode.local_depth().is_none()) {
            let started = Instant::now();
            writeln!(signed, "Q\t{epoch}\t{key}\t{rule_request}").unwrap();
            native_write += started.elapsed();
            entry.image.native_pair(
                [previous_rule.as_deref().unwrap(), &current_rule],
                &language,
                allowed,
                &mut costs,
                skip_empty,
                |blob, removed, added| {
                    let started = Instant::now();
                    write_delta(&mut signed, blob, removed, added);
                    native_write += started.elapsed();
                },
            );
            None
        } else if sparse {
            let [Some(a), Some(b)] = lite_plans.unwrap() else { unreachable!() };
            let start_write = Instant::now();
            writeln!(signed, "Q\t{epoch}\t{key}\t{rule_request}").unwrap();
            native_write += start_write.elapsed();
            let t0 = Instant::now();
            let mut candidates=Vec::new();
            let mut delta_time=Duration::ZERO;
            let mut collect=|blob:usize,old:Vec<Capture>,new:Vec<Capture>,left:&CaptureNames,right:&CaptureNames| {
                let t=Instant::now();
                max_rows=max_rows.max(old.len()+new.len());
                costs.old_keys+=old.len();
                costs.new_keys+=new.len();
                let (removed,added)=named_delta(old,new,left,right);
                if !removed.is_empty() || !added.is_empty() { candidates.push(blob); }
                delta_time+=t.elapsed();
            };
            let image = &entry.image;
            let index=image.lite.as_ref().unwrap();
            let equality_only = std::env::var("R5_LEX").as_deref()==Ok("E");
            if equality_only { /* identical compiled paths, common residual */ }
            else if files { candidates=index.file_hits([a,b],image.sources.len(),allowed); } else if std::env::var_os("R2_TOUCH").is_some() {
                let mut touch = |blob:usize,old:Vec<Capture>,new:Vec<Capture>,_:&CaptureNames,_:&CaptureNames| {
                    max_rows=max_rows.max(old.len()+new.len());
                    costs.old_keys+=old.len();
                    costs.new_keys+=new.len();
                    if !old.is_empty() || !new.is_empty() {candidates.push(blob);}
                };
                visits=index.touch_pair([a,b],image.sources.len(),allowed,&mut touch);
            } else if probe {visits=index.probe_pair([a,b],image.sources.len(),allowed,&mut collect);}
            else {index.stream_pair([a,b],image.sources.len(),allowed,&mut collect);}
            let duration=t0.elapsed();
            eprintln!("select {} {} {}",epoch,candidates.len(),duration.as_nanos());
            costs.matched+=duration.saturating_sub(delta_time);
            costs.subtract+=delta_time;
            costs.fallback_endpoints=2;
            if !candidates.is_empty() {
                let t=Instant::now();
                let mut names=CaptureNames::default();
                let raw=[rule_dir.join(previous_name.unwrap()),rule_dir.join(name)];
                let programs=raw.each_ref().map(|q|NativeProgram::read(q,&language,&mut names,false));
                let mut parser=Parser::new();
                parser.set_language(&language).unwrap();
                let mut cursor=QueryCursor::new();
                costs.compile+=t.elapsed();
                for blob in candidates {
                    let bytes=&image.sources[blob];
                    let t=Instant::now();
                    let tree=parser.parse(bytes,None).unwrap();
                    costs.parse+=t.elapsed();
                    costs.fallback_parses+=1;
                    costs.shared_fallback_parses+=1;
                    let t=Instant::now();
                    let [old,new]=programs.each_ref().map(|q|native_rows(&mut cursor,&q.full,&q.ids,&tree,bytes,None,true));
                    costs.matched+=t.elapsed();
                    let t=Instant::now();
                    let (removed,added)=named_delta(old,new,&names,&names);
                    costs.subtract+=t.elapsed();
                    let t=Instant::now();
                    write_delta(&mut signed,blob,removed,added);
                    native_write+=t.elapsed();
                }
            }
            None
        } else if streamed {
            let [Some(a), Some(b)] = lite_plans.unwrap() else { unreachable!() };
            let st = Instant::now();
            writeln!(signed, "Q\t{epoch}\t{key}\t{rule_request}").unwrap();
            native_write += st.elapsed();
            let mst = Instant::now();
            let mut w = Duration::ZERO;
            let mut sub = Duration::ZERO;
            if probe {
            visits = entry.image.lite.as_ref().unwrap().probe_pair([a,b], entry.image.sources.len(), allowed,
                |blob, old, new, previous_names, names| {
                    let started = Instant::now();
                    max_rows = max_rows.max(old.len()+new.len());
                    if let Some((_, _, scope)) = scope_plan {
                        costs.old_keys += old.iter().filter(|row| scope.contains(previous_names.names[row.0 as usize].as_str())).count();
                        costs.new_keys += new.iter().filter(|row| scope.contains(names.names[row.0 as usize].as_str())).count();
                    }
                    let (removed, added) = named_delta(old, new, previous_names, names);
                    sub += started.elapsed();
                    let out = Instant::now();
                    write_delta(&mut signed, blob, removed, added);
                    w += out.elapsed();
                });
            } else {
            entry.image.lite.as_ref().unwrap().stream_pair([a,b], entry.image.sources.len(), allowed,
                |blob, old, new, previous_names, names| {
                    let started = Instant::now();
                    max_rows = max_rows.max(old.len()+new.len());
                    if let Some((_, _, scope)) = scope_plan {
                        costs.old_keys += old.iter().filter(|row| scope.contains(previous_names.names[row.0 as usize].as_str())).count();
                        costs.new_keys += new.iter().filter(|row| scope.contains(names.names[row.0 as usize].as_str())).count();
                    }
                    let (removed, added) = named_delta(old, new, previous_names, names);
                    sub += started.elapsed();
                    let out = Instant::now();
                    write_delta(&mut signed, blob, removed, added);
                    w += out.elapsed();
                });
            }
            costs.matched += mst.elapsed().saturating_sub(sub+w);
            costs.subtract += sub;
            native_write += w;
            None
        } else if shared_fallback || mode.local_depth().is_some() {
            let force_whole = force_pair.as_deref().is_some_and(|pair| {
                pair.split_once(',').is_some_and(|(old, new)| Some(old) == previous_name && new == name)
            });
            let (left, right) = entry.image.pair_with_shared_fallback(
                previous_rule.as_deref().unwrap(),
                &current_rule,
                &language,
                allowed,
                epoch,
                &mut costs,
                lite_plans,
                force_whole,
            );
            Some((Some(left), right))
        } else {
            let previous = previous_rule.as_deref().map(|rule| {
                entry
                    .image
                    .query_contract(rule, &language, epoch, &mut costs, None, true, allowed)
            });
            let current = entry.image.query_contract(
                &current_rule,
                &language,
                epoch,
                &mut costs,
                overlay,
                original,
                allowed,
            );
            Some((previous, current))
        };
        let query_s = query_started.elapsed().saturating_sub(native_write).as_secs_f64();
        let mut regret_s = 0.0;
        if let Some(quote) = quote {
            let controller = entry.controller.entry(name.into()).or_default();
            if hit && !overlay_hit {
                controller.observe(query_s, quote);
            }
            regret_s = controller.regret_s;
        }
        let (suffix_hits, memo_entries) = entry.image.graph_counters();
        let output = Instant::now();
        let mut subtract = Duration::ZERO;
        if let Some((previous, (matches, names))) = result {
            if let Some((before, previous_names)) = previous {
                assert_eq!(before.len(), matches.len());
                writeln!(signed, "Q\t{epoch}\t{key}\t{rule_request}").unwrap();
                for (blob, (old, new)) in before.into_iter().zip(matches).enumerate() {
                    let started = Instant::now();
                    let diagnostic_scope = scope_plan.map(|(_, _, scope)| scope);
                    if let Some(scope) = diagnostic_scope {
                        costs.old_keys += old.iter().filter(|row| scope.contains(previous_names.names[row.0 as usize].as_str())).count();
                        costs.new_keys += new.iter().filter(|row| scope.contains(names.names[row.0 as usize].as_str())).count();
                    }
                    let (removed, added) = named_delta(old, new, &previous_names, &names);
                    subtract += started.elapsed();
                    write_delta(&mut signed, blob, removed, added);
                }
            } else {
                writeln!(signed, "Q\t{epoch}\t{key}\t{name}").unwrap();
                for (blob, mut captures) in matches.into_iter().enumerate() {
                    if original {
                        sort_named(&mut captures, &names);
                    }
                    for (capture, start, end) in captures {
                        writeln!(
                            signed,
                            "{blob}\t{}\t{start}\t{end}",
                            names.names[capture as usize]
                        )
                        .unwrap();
                    }
                }
            }
        }
        signed.flush().unwrap();
        if !streamed { max_rows = costs.old_keys + costs.new_keys; }
        let match_peak_extra = memory::peak().saturating_sub(before_match);
        let measured = memory::peak().max(before_match_peak).saturating_sub(baseline);
        assert!(
            measured <= limit,
            "{key} exceeded tracked budget: {measured} > {limit}"
        );
        let row = [
            costs.parse,
            costs.build,
            costs.load,
            costs.compile,
            costs.matched,
            costs.subtract + subtract,
            native_write + output.elapsed().saturating_sub(subtract),
            start.elapsed(),
        ];
        write!(
            timeline,
            "{epoch}\t{key}\t{name}\t{}\t{}\t{evictions}\t{}\t{}\t{measured}",
            mode.name(),
            u8::from(hit),
            u8::from(replaced),
            live()
        )
        .unwrap();
        for elapsed in row {
            write!(timeline, "\t{:.9}", elapsed.as_secs_f64()).unwrap();
        }
        writeln!(timeline, "\t{suffix_hits}\t{memo_entries}\t{}\t{}\t{:.9}\t{overlay_bytes}\t{}\t{}\t{overlay_evictions}\t{regret_s:.9}\t{query_s:.9}\t{:.9}\t{:.9}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{lite_supported}\t{}\t{visits}\t{match_peak_extra}\t{max_rows}\t{}",
            costs.guard_candidate_files, costs.lexical_file_skips, overlay_time.as_secs_f64(),
            u8::from(overlay_hit), u8::from(bought), quote.map_or(0.0, |q| q.buy_s),
            quote.map_or(0.0, |q| q.alternative_s), costs.shared_fallback_parses, costs.fallback_parses,
            costs.fallback_endpoints, costs.build_parses, costs.native_parses, costs.old_keys,
            costs.new_keys, costs.empty_native_endpoints, u8::from(streamed), u8::from(sparse)).unwrap();
        timeline.flush().unwrap();
        if mode == Representation::Native {
            pool.remove(key);
        }
    }
}
