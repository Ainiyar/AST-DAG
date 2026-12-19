//! Evaluation of original Java editor queries over syntax-kind projections.
#[cfg(feature = "phase9-service")]
#[path = "editor/service.rs"]
pub mod service;

use std::{
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::{self, File},
    io::{BufRead, BufWriter, Write},
    path::Path,
    rc::Rc,
    time::{Duration, Instant},
};

use streaming_iterator::StreamingIterator;
use tree_sitter::{Language, Parser, Query, QueryCursor, Tree};

use crate::rewrite_index::position_work;
use crate::{
    path_rule::{Label, Selector},
    rewrite_index::branches::Pattern,
    rewrite_index::{
        AnchoredGuards, CachedPaths, Factored, LayoutScope, LiteralFiles, LivePaths, Projection,
        Range, Symbols, range_change,
    },
    rules,
    workload::{BlobStore, Workload, edit},
    write_history,
};

type Capture = (u32, u32, u32);
type Matches = Vec<Vec<Capture>>;
#[path = "editor/guard_delta.rs"]
mod guard_delta;
use guard_delta::{AddedDenials, GuardDeltaMode};
#[path = "editor/positive_delta.rs"]
mod positive_delta;
use positive_delta::{PositiveDelta, SupportLookup, structural_projection};
type Changes = Vec<(Vec<Capture>, Vec<Capture>)>;

#[derive(Default)]
struct CaptureNames {
    ids: HashMap<String, u32>,
    names: Vec<String>,
}

impl CaptureNames {
    fn register<'a>(&mut self, names: impl IntoIterator<Item = &'a str>) {
        for name in names.into_iter().collect::<BTreeSet<_>>() {
            self.ids.entry(name.to_owned()).or_insert_with(|| {
                let id = self.names.len() as u32;
                self.names.push(name.to_owned());
                id
            });
        }
    }
}

#[derive(Clone)]
struct Arm {
    rule: Selector,
    climb: usize,
    captures: Vec<u32>,
    predicate: Option<Rc<TextPredicate>>,
    predicate_climb: usize,
}

enum TextMatcher {
    Equal(Vec<u8>),
    Regex(regex::bytes::Regex),
}

struct TextPredicate {
    key: String,
    matcher: TextMatcher,
    negated: bool,
    mandatory_gram: Option<[u8; 3]>,
}

fn mandatory_grams(hir: &regex_syntax::hir::Hir) -> BTreeSet<[u8; 3]> {
    use regex_syntax::hir::{HirKind, Literal};
    match hir.kind() {
        HirKind::Literal(Literal(bytes)) => bytes
            .windows(3)
            .map(|chunk| [chunk[0], chunk[1], chunk[2]])
            .collect(),
        HirKind::Concat(parts) => parts.iter().flat_map(mandatory_grams).collect(),
        HirKind::Alternation(parts) => {
            let (first, rest) = parts.split_first().unwrap();
            let mut common = mandatory_grams(first);
            for part in rest {
                let other = mandatory_grams(part);
                common.retain(|gram| other.contains(gram));
            }
            common
        }
        HirKind::Capture(capture) => mandatory_grams(&capture.sub),
        HirKind::Repetition(repeat) if repeat.min > 0 => mandatory_grams(&repeat.sub),
        _ => BTreeSet::new(),
    }
}

impl TextPredicate {
    fn compile(operator: &str, encoded: &str) -> Self {
        let text: Vec<_> = encoded
            .as_bytes()
            .chunks_exact(2)
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
            .collect();
        let matcher = match operator {
            "#eq?" | "#not-eq?" => TextMatcher::Equal(text),
            "#match?" | "#not-match?" => TextMatcher::Regex(
                regex::bytes::Regex::new(std::str::from_utf8(&text).unwrap()).unwrap(),
            ),
            _ => unreachable!("unrecognized text predicate: {operator}"),
        };
        static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let mandatory_gram = if let TextMatcher::Regex(regex) = &matcher
            && operator == "#match?"
            && *ENABLED.get_or_init(|| std::env::var_os("ASTDAG_PHASE17_TRIGRAM").is_some_and(|value| value == "1"))
        {
            regex_syntax::ParserBuilder::new()
                .utf8(false)
                .build()
                .parse(regex.as_str())
                .ok()
                .and_then(|ast| mandatory_grams(&ast).into_iter().next())
        } else {
            None
        };
        Self {
            key: format!("{operator}\t{encoded}"),
            matcher,
            negated: operator.starts_with("#not-"),
            mandatory_gram,
        }
    }

    fn necessary_bytes(&self) -> Option<&[u8]> {
        if self.negated {
            return None;
        }
        match &self.matcher {
            TextMatcher::Equal(bytes) => Some(bytes),
            TextMatcher::Regex(_) => self.mandatory_gram.as_ref().map(|bytes| bytes.as_slice()),
        }
    }

    fn matches(&self, value: &[u8]) -> bool {
        let matched = match &self.matcher {
            TextMatcher::Equal(literal) => value == literal,
            TextMatcher::Regex(regex) => regex.is_match(value),
        };
        matched != self.negated
    }
}

fn compile_arms(
    source: &str,
    language: &Language,
    symbols: &Symbols,
    names: &CaptureNames,
    predicate: Option<Rc<TextPredicate>>,
) -> Vec<Arm> {
    let arms: Vec<_> = source
        .lines()
        .map(|line| {
            let (capture, nodes) = line.split_once('\t').unwrap();
            (capture, nodes.split('\t').collect::<Vec<_>>())
        })
        .collect();
    let mut kinds: Vec<_> = symbols.kinds.iter().copied().collect();
    kinds.sort_unstable();
    let mut result: Vec<Arm> = Vec::new();
    for (capture, route) in arms {
        let chunks = route.chunks_exact(3);
        let climb = chunks
            .remainder()
            .first()
            .map_or(0, |raw| raw.parse().unwrap());
        let predicate_climb = chunks
            .remainder()
            .get(1)
            .map_or(climb, |raw| raw.parse().unwrap());
        let segments: Vec<_> = chunks.collect();
        let last = segments.last().unwrap();
        let kind = |node: &[&str]| language.id_for_node_kind(node[1], node[0] == "named");
        let field = |name: &str| {
            if name.is_empty() {
                0
            } else {
                language.field_id_for_name(name).unwrap().get()
            }
        };
        let targets = if last[0] == "named" && last[1] == "_" {
            if let Some(parent) = segments.iter().rev().nth(1) {
                let parent_kind = kind(parent);
                let parent_field = field(parent[2]);
                let mut matching: Vec<_> = symbols
                    .labels
                    .iter()
                    .filter_map(|edge| {
                        (edge.parent == parent_kind
                            && (parent_field == 0 || parent_field == edge.field)
                            && language.node_kind_is_named(edge.child))
                        .then_some(edge.child)
                    })
                    .collect();
                matching.sort_unstable();
                matching.dedup();
                matching
            } else {
                kinds
                    .iter()
                    .copied()
                    .filter(|&id| language.node_kind_is_named(id))
                    .collect()
            }
        } else {
            let target = kind(last);
            if symbols.kinds.contains(&target) {
                vec![target]
            } else {
                Vec::new()
            }
        };
        for target in targets {
            let mut edges = Vec::new();
            for (index, pair) in segments.windows(2).enumerate() {
                let child = if index + 2 == segments.len() {
                    target
                } else {
                    kind(pair[1])
                };
                edges.push(Label {
                    parent: kind(pair[0]),
                    field: field(pair[0][2]),
                    child,
                });
            }
            let capture = names.ids[capture];
            if let Some(arm) = result.iter_mut().find(|arm| {
                arm.rule.name == Some(u32::from(target))
                    && arm.rule.edges == edges
                    && arm.climb == climb
                    && arm.predicate_climb == predicate_climb
            }) {
                if !arm.captures.contains(&capture) {
                    arm.captures.push(capture);
                }
            } else {
                result.push(Arm {
                    rule: Selector::adjacent(target, edges, &symbols.labels),
                    climb,
                    captures: vec![capture],
                    predicate: predicate.clone(),
                    predicate_climb,
                });
            }
        }
    }
    result
}

enum Compiled {
    Native(Box<NativeProgram>),
    Indexed(Vec<Arm>, Vec<BranchArm>, Option<Box<NativeFallback>>),
}

struct NativeFallback {
    query: Query,
    language: Language,
    ids: Vec<u32>,
    complete: bool,
    original_source: Option<String>,
}

#[derive(Clone)]
struct BranchArm {
    pattern: Pattern,
    key: String,
    captures: Vec<Vec<u32>>,
}

fn optional_arms(file: &Path, extension: &str) -> String {
    match fs::read_to_string(file.with_extension(extension)) {
        Ok(source) => source,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(error) => panic!("reading {extension} for {}: {error}", file.display()),
    }
}

fn has_ordered_children(file: &Path) -> bool {
    fs::metadata(file.with_extension("branches.tsv")).is_ok_and(|metadata| metadata.len() > 0)
}

fn compile_branches(source: &str, language: &Language, names: &CaptureNames) -> Vec<BranchArm> {
    let rows: Vec<_> = source
        .lines()
        .map(|line| line.split_once('\t').unwrap())
        .collect();
    let mut programs = BTreeMap::new();
    for (name, route) in rows {
        let (index, structure) = route.split_once('\t').unwrap();
        let program = programs.entry(structure).or_insert_with(|| {
            let pattern = Pattern::compile(structure, language);
            let captures = vec![Vec::new(); pattern.len()];
            BranchArm {
                pattern,
                key: structure.to_owned(),
                captures,
            }
        });
        let index: usize = index.parse().unwrap();
        program.captures[index].push(names.ids[name]);
    }
    programs.into_values().collect()
}

fn compile_text_arms(
    source: &str,
    language: &Language,
    symbols: &Symbols,
    names: &CaptureNames,
) -> Vec<Arm> {
    let mut predicates = HashMap::new();
    let mut arms = Vec::new();
    for line in source.lines() {
        let (capture, rest) = line.split_once('\t').unwrap();
        let (op, rest) = rest.split_once('\t').unwrap();
        let (encoded, path) = rest.split_once('\t').unwrap();
        let predicate = predicates
            .entry((op, encoded))
            .or_insert_with(|| Rc::new(TextPredicate::compile(op, encoded)));
        arms.extend(compile_arms(
            &format!("{capture}\t{path}"),
            language,
            symbols,
            names,
            Some(predicate.clone()),
        ));
    }
    arms
}

struct Clause {
    start: usize,
    end: usize,
    labels: Vec<u32>,
}

struct NativeSubset {
    definitions: Definitions,
    clauses: Vec<Clause>,
    source: String,
    language: Language,
}

struct NativeProgram {
    full: Query,
    ids: Vec<u32>,
    names: HashMap<String, u32>,
    subset: Option<NativeSubset>,
    complete: bool,
}

impl NativeProgram {
    fn read(file: &Path, language: &Language, names: &mut CaptureNames, incremental: bool) -> Self {
        let source = fs::read_to_string(file.with_extension("scm")).unwrap();
        let full = Query::new(language, &source).unwrap();
        names.register(full.capture_names().iter().copied());
        let ids: Vec<_> = full
            .capture_names()
            .iter()
            .map(|name| names.ids[*name])
            .collect();
        let lookup = full
            .capture_names()
            .iter()
            .zip(&ids)
            .map(|(&name, &id)| (name.to_owned(), id))
            .collect::<HashMap<_, _>>();
        let subset = incremental.then(|| {
            let routes = fs::read_to_string(file.with_extension("tsv")).unwrap();
            let mut definitions = Definitions::new();
            for row in routes.lines() {
                let (capture, route) = row.split_once('\t').unwrap();
                definitions
                    .entry(lookup[capture])
                    .or_default()
                    .push(CaptureRule::Native(route.to_owned()));
            }
            for row in optional_arms(file, "branches.tsv").lines() {
                let (capture, route) = row.split_once('\t').unwrap();
                definitions
                    .entry(lookup[capture])
                    .or_default()
                    .push(CaptureRule::Branch(route.to_owned()));
            }
            for row in optional_arms(file, "text.tsv").lines() {
                let (capture, route) = row.split_once('\t').unwrap();
                definitions
                    .entry(lookup[capture])
                    .or_default()
                    .push(CaptureRule::Text(route.to_owned()));
            }
            let fallback = optional_arms(file, "fallback.scm");
            if !fallback.trim().is_empty() {
                let query = Query::new(language, &fallback).unwrap();
                for name in query.capture_names() {
                    definitions
                        .entry(lookup[*name])
                        .or_default()
                        .push(CaptureRule::Native(fallback.clone()));
                }
            }
            for group in definitions.values_mut() {
                group.sort_unstable();
                group.dedup();
            }
            let map = fs::read_to_string(file.with_extension("captures.tsv")).unwrap();
            let clauses = map
                .lines()
                .map(|line| {
                    let mut fields = line.split('\t');
                    let start = fields.next().unwrap().parse().unwrap();
                    let end = fields.next().unwrap().parse().unwrap();
                    let labels = fields.map(|name| lookup[name]).collect();
                    Clause { start, end, labels }
                })
                .collect();
            NativeSubset {
                definitions,
                clauses,
                source,
                language: language.clone(),
            }
        });
        Self {
            full,
            ids,
            names: lookup,
            subset,
            complete: false,
        }
    }

    fn filtered(&self, labels: &BTreeSet<u32>) -> Option<(Query, Vec<u32>)> {
        let subset = self.subset.as_ref().unwrap();
        let mut source = String::new();
        for clause in &subset.clauses {
            if clause.labels.iter().any(|id| labels.contains(id)) {
                source.push_str(&subset.source[clause.start..clause.end]);
                source.push('\n');
            }
        }
        if source.is_empty() {
            return None;
        }
        let query = Query::new(&subset.language, &source).unwrap();
        let ids = query
            .capture_names()
            .iter()
            .map(|name| self.names[*name])
            .collect();
        Some((query, ids))
    }
}

fn native_rows(
    cursor: &mut QueryCursor,
    query: &Query,
    captures: &[u32],
    tree: &Tree,
    bytes: &[u8],
    included: Option<&BTreeSet<u32>>,
    complete: bool,
) -> Vec<Capture> {
    let mut found = cursor.matches(query, tree.root_node(), bytes);
    let mut result = Vec::new();
    while let Some(hit) = found.next() {
        result.extend(hit.captures.iter().filter_map(|cap| {
            let id = captures[cap.index as usize];
            included
                .is_none_or(|labels| labels.contains(&id))
                .then_some((id, cap.node.start_byte() as u32, cap.node.end_byte() as u32))
        }));
    }
    assert!(
        !complete || !cursor.did_exceed_match_limit(),
        "incomplete native match frontier"
    );
    result.sort_unstable();
    result.dedup();
    result
}

struct OracleProgram {
    query: NativeProgram,
    rows: Matches,
    compile: Duration,
    matched: Duration,
}

struct BatchOracle {
    programs: Vec<OracleProgram>,
    episodes: Vec<usize>,
    parse: Duration,
    load: Duration,
}

impl BatchOracle {
    fn evaluate(
        input: &Path,
        rule_files: &[std::path::PathBuf],
        blob_count: usize,
        language: &Language,
        names: &mut CaptureNames,
    ) -> Self {
        let mut paths = HashMap::new();
        let mut programs = Vec::new();
        let episodes = rule_files
            .iter()
            .map(|file| {
                *paths.entry(file).or_insert_with(|| {
                    let start = Instant::now();
                    let query = NativeProgram::read(file, language, names, false);
                    let index = programs.len();
                    programs.push(OracleProgram {
                        query,
                        rows: Vec::with_capacity(blob_count),
                        compile: start.elapsed(),
                        matched: Duration::ZERO,
                    });
                    index
                })
            })
            .collect();
        let mut parser = Parser::new();
        parser.set_language(language).unwrap();
        let mut store = BlobStore::open(input);
        let mut cursor = QueryCursor::new();
        let (mut parse, mut load) = (Duration::ZERO, Duration::ZERO);
        for blob in 0..blob_count {
            let start = Instant::now();
            let bytes = store.read(blob);
            load += start.elapsed();
            let start = Instant::now();
            let tree = parser.parse(&bytes, None).unwrap();
            parse += start.elapsed();
            for program in &mut programs {
                let start = Instant::now();
                let rows = native_rows(
                    &mut cursor,
                    &program.query.full,
                    &program.query.ids,
                    &tree,
                    &bytes,
                    None,
                    false,
                );
                program.matched += start.elapsed();
                program.rows.push(rows);
            }
        }
        Self {
            programs,
            episodes,
            parse,
            load,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GraphPlan {
    Guarded,
    Leaf,
    Fused,
    Fallback,
    Fresh,
    Pushdown,
    PushdownLexical,
}

impl GraphPlan {
    fn pushdown(self) -> bool {
        matches!(self, Self::Pushdown | Self::PushdownLexical)
    }
}

#[derive(Default)]
struct NativeStages {
    parse: Duration,
    load: Duration,
    filtered_compile: Duration,
    guard_candidate_files: usize,
    lexical_file_skips: usize,
    projection: Duration,
    positive_positions: usize,
    guard_positions: usize,
    scope_keys_read: usize,
    finding_keys_probed: usize,
    witness_keys_probed: usize,
    direct_guard_delta: bool,
    serial_first_stage_keys: usize,
    direct_positive_delta: bool,
    removed_arm_positions: usize,
    added_arm_positions: usize,
    support_candidate_blobs: usize,
    support_candidate_keys: usize,
    retained_support_positions: usize,
    preserved_by_shared_support: usize,
    direct_paired_branch: bool,
    paired_shape_states: usize,
    paired_delta_shapes: usize,
    paired_reachable_shapes: usize,
    paired_occurrence_states: usize,
    bilateral_files: usize,
    bilateral_skipped_layouts: usize,
    bilateral_examined_layouts: usize,
    bilateral_candidate_positions: usize,
    bilateral_scoped_files: usize,
    bilateral_positive_probes: usize,
    bilateral_seeded_positives: usize,
}

struct StreamedTrees {
    blobs: Option<BlobStore>,
    head: HashMap<usize, (Tree, Vec<u8>)>,
    parser: Parser,
}

#[derive(Default)]
struct NativeTrees {
    cached: Vec<Tree>,
    streamed: Option<StreamedTrees>,
    stages: NativeStages,
}

impl NativeTrees {
    fn streaming(input: &Path, language: &Language) -> Self {
        let mut parser = Parser::new();
        parser.set_language(language).unwrap();
        Self {
            streamed: Some(StreamedTrees {
                blobs: Some(BlobStore::open(input)),
                head: HashMap::new(),
                parser,
            }),
            ..Self::default()
        }
    }

    fn active_only(language: &Language) -> Self {
        let mut parser = Parser::new();
        parser.set_language(language).unwrap();
        Self {
            streamed: Some(StreamedTrees {
                blobs: None,
                head: HashMap::new(),
                parser,
            }),
            ..Self::default()
        }
    }

    fn read_head(&mut self, blobs: &std::collections::HashSet<usize>) {
        let stream = self.streamed.as_mut().unwrap();
        let mut blobs: Vec<_> = blobs.iter().copied().collect();
        blobs.sort_unstable();
        for blob in blobs {
            let start = Instant::now();
            let bytes = stream.blobs.as_mut().unwrap().read(blob);
            self.stages.load += start.elapsed();
            let start = Instant::now();
            let tree = stream.parser.parse(&bytes, None).unwrap();
            self.stages.parse += start.elapsed();
            stream.head.insert(blob, (tree, bytes));
        }
    }

    fn with_blob<T>(
        &mut self,
        blob: usize,
        cached_bytes: &[u8],
        apply: impl FnOnce(&Tree, &[u8]) -> T,
    ) -> T {
        let Some(stream) = &mut self.streamed else {
            return apply(&self.cached[blob], cached_bytes);
        };
        if let Some((tree, bytes)) = stream.head.get(&blob) {
            return apply(
                tree,
                if stream.blobs.is_some() {
                    bytes
                } else {
                    cached_bytes
                },
            );
        }
        if stream.blobs.is_none() {
            let start = Instant::now();
            let tree = stream.parser.parse(cached_bytes, None).unwrap();
            self.stages.parse += start.elapsed();
            let result = apply(&tree, cached_bytes);
            stream.head.insert(blob, (tree, Vec::new()));
            return result;
        }
        let start = Instant::now();
        let bytes = stream.blobs.as_mut().unwrap().read(blob);
        self.stages.load += start.elapsed();
        let start = Instant::now();
        let tree = stream.parser.parse(&bytes, None).unwrap();
        self.stages.parse += start.elapsed();
        apply(&tree, &bytes)
    }

    fn len(&self) -> usize {
        self.streamed
            .as_ref()
            .map_or(self.cached.len(), |stream| stream.head.len())
    }
}

enum Engine {
    Graph(Factored, GraphPlan),
    Prefix(CachedPaths, bool),
    LivePrefix(LivePaths, bool),
    Native(NativeTrees, bool),
}

impl Engine {
    fn pushes_guards(&self) -> bool {
        match self {
            Self::Graph(_, plan) => plan.pushdown(),
            Self::Prefix(paths, _) => paths.index.literal_files.is_some(),
            Self::LivePrefix(paths, _) => paths.index.literal_files.is_some(),
            Self::Native(..) => false,
        }
    }

    fn literal_files(&mut self) -> Option<&mut LiteralFiles> {
        match self {
            Self::Graph(graph, GraphPlan::PushdownLexical) => Some(&mut graph.literal_files),
            Self::Prefix(paths, _) => paths.index.literal_files.as_mut(),
            Self::LivePrefix(paths, _) => paths.index.literal_files.as_mut(),
            _ => None,
        }
    }

    fn select_findings(
        &mut self,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        policy: &ProjectionPolicy,
        names: &CaptureNames,
        included: Option<&BTreeSet<u32>>,
        stages: &mut NativeStages,
    ) -> Matches {
        if !self.pushes_guards() || policy.internal.is_empty() {
            let rows = self.select(query, symbols, blobs, sources, included, stages);
            stages.positive_positions += rows.iter().map(Vec::len).sum::<usize>();
            let start = Instant::now();
            let findings = policy.project(rows);
            stages.projection += start.elapsed();
            return findings;
        }
        let positives: BTreeSet<_> = names
            .ids
            .values()
            .copied()
            .filter(|id| {
                !policy.internal.contains(id) && included.is_none_or(|labels| labels.contains(id))
            })
            .collect();
        let mut rows = self.select(query, symbols, blobs, sources, Some(&positives), stages);
        stages.positive_positions += rows.iter().map(Vec::len).sum::<usize>();
        let guards: BTreeSet<_> = policy
            .guards
            .iter()
            .filter(|(finding, _)| positives.contains(finding))
            .flat_map(|(_, guards)| guards.iter().map(|&(id, _, _)| id))
            .collect();
        if guards.is_empty() {
            return rows;
        }
        let scopes: Vec<_> = rows
            .iter()
            .map(|row| {
                LayoutScope::from_ranges(
                    row.iter()
                        .filter_map(|&(id, lo, hi)| {
                            policy.guards.contains_key(&id).then_some((lo, hi))
                        })
                        .collect(),
                )
            })
            .collect();
        stages.guard_candidate_files += scopes.iter().filter(|scope| !scope.is_empty()).count();
        self.select_scoped_guards(
            query, symbols, blobs, sources, &guards, &scopes, &mut rows, stages,
        );
        let start = Instant::now();
        let findings = policy.project(rows);
        stages.projection += start.elapsed();
        findings
    }

    fn select_scoped_guards(
        &mut self,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        guards: &BTreeSet<u32>,
        scopes: &[LayoutScope],
        rows: &mut Matches,
        stages: &mut NativeStages,
    ) {
        self.select_scoped_captures(query, symbols, blobs, sources, guards, scopes, rows, stages);
        stages.guard_positions += rows
            .iter()
            .flatten()
            .filter(|item| guards.contains(&item.0))
            .count();
    }

    fn select_scoped_captures(
        &mut self,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        captures_to_select: &BTreeSet<u32>,
        scopes: &[LayoutScope],
        rows: &mut Matches,
        stages: &mut NativeStages,
    ) {
        let Compiled::Indexed(arms, branches, None) = query else {
            unreachable!()
        };
        let mut anchored = AnchoredGuards::default();
        for arm in arms {
            let captures: Vec<_> = arm
                .captures
                .iter()
                .copied()
                .filter(|id| captures_to_select.contains(id))
                .collect();
            if captures.is_empty() {
                continue;
            }
            if arm.predicate.is_none()
                && let Self::Graph(graph, _) = self
                && graph.anchored_guard(
                    &arm.rule,
                    arm.climb,
                    &symbols.labels,
                    &captures,
                    &mut anchored,
                )
            {
                continue;
            }
            let literal = arm.predicate.as_deref().and_then(|predicate| {
                let bytes = predicate.necessary_bytes()?;
                self.literal_files()?
                    .literal_slot(bytes)
                    .map(|bit| (bit, memchr::memmem::Finder::new(bytes)))
            });
            for ((&blob, scope), row) in blobs.iter().zip(scopes).zip(&mut *rows) {
                if scope.is_empty() {
                    continue;
                }
                let source = sources[blob];
                if let Some((bit, finder)) = &literal
                    && !self
                        .literal_files()
                        .unwrap()
                        .file_may_contain(blob, *bit, source, finder)
                {
                    stages.lexical_file_skips += 1;
                    continue;
                }
                let emit = |(lo, hi), (start, end): Range| {
                    if arm.predicate.as_ref().is_none_or(|predicate| {
                        predicate.matches(&source[start as usize..end as usize])
                    }) {
                        row.extend(captures.iter().map(|&id| (id, lo, hi)));
                    }
                };
                match self {
                    Self::Graph(graph, _) => graph.dag.scoped_route(
                        blob,
                        &arm.rule,
                        scope,
                        arm.climb,
                        arm.predicate_climb,
                        emit,
                    ),
                    Self::Prefix(paths, _) => paths.index.scoped_route(
                        blob,
                        &arm.rule,
                        scope,
                        arm.climb,
                        arm.predicate_climb,
                        emit,
                    ),
                    Self::LivePrefix(paths, _) => paths.index.scoped_route(
                        blob,
                        &arm.rule,
                        scope,
                        arm.climb,
                        arm.predicate_climb,
                        emit,
                    ),
                    Self::Native(..) => unreachable!(),
                }
            }
        }
        if let Self::Graph(graph, _) = self {
            for ((&blob, scope), row) in blobs.iter().zip(scopes).zip(&mut *rows) {
                anchored.select(&graph.dag, blob, scope, row);
            }
        }
        for branch in branches {
            let captures: Vec<Vec<_>> = branch
                .captures
                .iter()
                .map(|ids| {
                    ids.iter()
                        .copied()
                        .filter(|id| captures_to_select.contains(id))
                        .collect()
                })
                .collect();
            if captures.iter().any(|group| !group.is_empty()) {
                let pattern = &branch.pattern;
                let labels = &symbols.labels;
                match self {
                    Self::Graph(graph, _) => graph
                        .scoped_branch_positions(pattern, labels, blobs, scopes, &captures, rows),
                    Self::Prefix(paths, _) => paths.index.branch_positions_with_scopes(
                        pattern,
                        labels,
                        blobs,
                        Some(scopes),
                        &captures,
                        rows,
                    ),
                    Self::LivePrefix(paths, _) => paths.index.branch_positions_with_scopes(
                        pattern,
                        labels,
                        blobs,
                        Some(scopes),
                        &captures,
                        rows,
                    ),
                    Self::Native(..) => unreachable!(),
                }
            }
        }
        for row in rows {
            row.sort_unstable();
            row.dedup();
        }
    }

    fn enable_ordered_children(&mut self, enabled: bool) {
        match self {
            Self::Prefix(paths, _) => paths.index.ordered_children = enabled,
            Self::LivePrefix(paths, _) => paths.index.ordered_children = enabled,
            _ => {}
        }
    }

    fn import(&mut self, tree: Tree, symbols: &mut Symbols) {
        match self {
            Self::Graph(graph, _) => graph.dag.push_syntax(&tree, symbols),
            Self::Prefix(paths, _) => paths.index.push(&Projection::syntax(&tree, symbols)),
            Self::LivePrefix(paths, _) => paths.index.push(&Projection::syntax(&tree, symbols)),
            Self::Native(trees, _) => trees.cached.push(tree),
        }
    }

    fn occurrence_payload(&self) -> [usize; 5] {
        match self {
            Self::Prefix(paths, _) => paths.index.occurrence_payload(),
            Self::LivePrefix(paths, _) => paths.index.occurrence_payload(),
            _ => [0; 5],
        }
    }

    fn finish(&mut self) {
        if let Self::Graph(graph, _) = self {
            graph.finish();
        }
    }

    fn sizes(&self) -> (usize, usize) {
        match self {
            Self::Graph(graph, _) => graph.dag.size(),
            Self::Prefix(paths, _) => paths.index.size(),
            Self::LivePrefix(paths, _) => paths.index.size(),
            Self::Native(trees, _) => (trees.len(), 0),
        }
    }

    fn compile(
        &self,
        file: &Path,
        language: &Language,
        symbols: &Symbols,
        names: &mut CaptureNames,
    ) -> Compiled {
        self.compile_contract(file, language, symbols, names, false)
    }

    fn compile_contract(
        &self,
        file: &Path,
        language: &Language,
        symbols: &Symbols,
        names: &mut CaptureNames,
        original: bool,
    ) -> Compiled {
        match self {
            Self::Native(_, incremental) => {
                let mut program = NativeProgram::read(file, language, names, *incremental);
                program.complete = original;
                Compiled::Native(Box::new(program))
            }
            _ => {
                let routes = fs::read_to_string(file.with_extension("tsv")).unwrap();
                let branches = optional_arms(file, "branches.tsv");
                let text = optional_arms(file, "text.tsv");
                let fallback = if original || matches!(self, Self::Graph(_, GraphPlan::Fallback)) {
                    let source = optional_arms(file, "fallback.scm");
                    (!source.trim().is_empty()).then(|| (Query::new(language, &source).unwrap(), source))
                } else {
                    None
                };
                names.register(
                    [&routes, &branches, &text]
                        .into_iter()
                        .flat_map(|source| {
                            source.lines().map(|line| line.split_once('\t').unwrap().0)
                        })
                        .chain(
                            fallback
                                .iter()
                                .flat_map(|(query, _)| query.capture_names().iter().copied()),
                        ),
                );
                let mut arms = compile_arms(&routes, language, symbols, names, None);
                arms.extend(compile_text_arms(&text, language, symbols, names));
                let fallback = fallback.map(|(query, source)| {
                    Box::new(NativeFallback {
                        ids: query
                            .capture_names()
                            .iter()
                            .map(|name| names.ids[*name])
                            .collect(),
                        query,
                        language: language.clone(),
                        complete: original,
                        original_source: original.then_some(source),
                    })
                });
                Compiled::Indexed(arms, compile_branches(&branches, language, names), fallback)
            }
        }
    }

    fn select(
        &mut self,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        included: Option<&BTreeSet<u32>>,
        stages: &mut NativeStages,
    ) -> Matches {
        if let (Self::Native(trees, _), Compiled::Native(program)) = (&mut *self, query) {
            let filtered;
            let (query, captures) =
                if let Some(labels) = included.filter(|_| program.subset.is_some()) {
                    let compile_started = Instant::now();
                    filtered = program.filtered(labels);
                    stages.filtered_compile += compile_started.elapsed();
                    let Some((query, captures)) = &filtered else {
                        return vec![Vec::new(); blobs.len()];
                    };
                    (query, captures)
                } else {
                    (&program.full, &program.ids)
                };
            let mut cursor = QueryCursor::new();
            let found = blobs
                .iter()
                .map(|&blob| {
                    trees.with_blob(blob, sources[blob], |tree, bytes| {
                        native_rows(
                            &mut cursor,
                            query,
                            captures,
                            tree,
                            bytes,
                            included,
                            program.complete,
                        )
                    })
                })
                .collect();
            let streamed = std::mem::take(&mut trees.stages);
            stages.parse += streamed.parse;
            stages.load += streamed.load;
            return found;
        }
        let Compiled::Indexed(arms, branches, fallback) = query else {
            unreachable!()
        };
        let mut selected = vec![Vec::new(); blobs.len()];
        let fused = matches!(
            self,
            Self::Graph(_, GraphPlan::Fused) | Self::Prefix(_, true) | Self::LivePrefix(_, true)
        );
        let push = |output: &mut Vec<Capture>,
                    arm: &Arm,
                    ranges: &[Range],
                    filter: &[Range],
                    source: &[u8]| {
            for (&(start, end), &(lo, hi)) in ranges.iter().zip(filter) {
                if arm
                    .predicate
                    .as_ref()
                    .is_some_and(|test| !test.matches(&source[lo as usize..hi as usize]))
                {
                    continue;
                }
                output.extend(
                    arm.captures
                        .iter()
                        .filter(|id| included.is_none_or(|labels| labels.contains(*id)))
                        .map(|&capture| (capture, start, end)),
                );
            }
        };
        let mut groups: Vec<Vec<&Arm>> = Vec::new();
        let mut routes = HashMap::new();
        for arm in arms {
            if included.is_some_and(|labels| !arm.captures.iter().any(|id| labels.contains(id))) {
                continue;
            }
            if !fused {
                groups.push(vec![arm]);
            } else {
                let index = *routes
                    .entry((arm.rule.name, &arm.rule.edges))
                    .or_insert_with(|| {
                        groups.push(Vec::new());
                        groups.len() - 1
                    });
                groups[index].push(arm);
            }
        }
        for mut group in groups {
            if let &[arm] = group.as_slice()
                && arm.predicate_climb == arm.climb
            {
                let filtered;
                let indices;
                let blobs = if let Some(bytes) = arm
                    .predicate
                    .as_deref()
                    .and_then(TextPredicate::necessary_bytes)
                    && let Some(literals) = self.literal_files()
                    && let Some(bit) = literals.literal_slot(bytes)
                {
                    let finder = memchr::memmem::Finder::new(bytes);
                    let (survivors, subset) = blobs
                        .iter()
                        .copied()
                        .enumerate()
                        .filter(|&(_, blob)| {
                            literals.file_may_contain(blob, bit, sources[blob], &finder)
                        })
                        .unzip::<_, _, Vec<_>, Vec<_>>();
                    indices = Some(survivors);
                    filtered = subset;
                    stages.lexical_file_skips += blobs.len() - filtered.len();
                    &filtered
                } else {
                    indices = None;
                    blobs
                };
                let ranges = match self {
                    Self::Graph(graph, strategy)
                        if *strategy != GraphPlan::Leaf && arm.climb > 0 =>
                    {
                        graph.guarded_positions(&arm.rule, &symbols.labels, blobs, arm.climb)
                    }
                    Self::Graph(graph, _) => {
                        graph.positions(&arm.rule, &symbols.labels, blobs, arm.climb)
                    }
                    Self::Prefix(paths, _) => paths.positions(&arm.rule, blobs, arm.climb),
                    Self::LivePrefix(paths, _) => paths.positions(&arm.rule, blobs, arm.climb),
                    Self::Native(..) => unreachable!(),
                };
                for (i, (ranges, &blob)) in ranges.into_iter().zip(blobs).enumerate() {
                    let index = indices.as_ref().map_or(i, |indices| indices[i]);
                    push(&mut selected[index], arm, &ranges, &ranges, sources[blob]);
                }
            } else {
                group.sort_unstable_by_key(|arm| arm.climb);
                let mut climbs: Vec<_> = group
                    .iter()
                    .flat_map(|arm| [arm.climb, arm.predicate_climb])
                    .collect();
                climbs.sort_unstable();
                climbs.dedup();
                let rule = &group[0].rule;
                let ranges = match self {
                    Self::Graph(graph, _) => graph.projected(rule, &symbols.labels, blobs, &climbs),
                    Self::Prefix(paths, _) => paths.projected(rule, blobs, &climbs),
                    Self::LivePrefix(paths, _) => paths.projected(rule, blobs, &climbs),
                    Self::Native(..) => unreachable!(),
                };
                for ((row, by_capture), &blob) in selected.iter_mut().zip(ranges).zip(blobs) {
                    for &arm in &group {
                        let range = climbs.binary_search(&arm.climb).unwrap();
                        let filter = climbs.binary_search(&arm.predicate_climb).unwrap();
                        push(
                            row,
                            arm,
                            &by_capture[range],
                            &by_capture[filter],
                            sources[blob],
                        );
                    }
                }
            }
        }
        for arm in branches {
            let mut captures = arm.captures.clone();
            if let Some(labels) = included {
                for group in &mut captures {
                    group.retain(|capture| labels.contains(capture));
                }
                if captures.iter().all(Vec::is_empty) {
                    continue;
                }
            }
            match self {
                Self::Graph(graph, _) => graph.branch_positions(
                    &arm.pattern,
                    &symbols.labels,
                    blobs,
                    &captures,
                    &mut selected,
                ),
                Self::Prefix(paths, _) => paths.index.branch_positions(
                    &arm.pattern,
                    &symbols.labels,
                    blobs,
                    &captures,
                    &mut selected,
                ),
                Self::LivePrefix(paths, _) => paths.index.branch_positions(
                    &arm.pattern,
                    &symbols.labels,
                    blobs,
                    &captures,
                    &mut selected,
                ),
                Self::Native(..) => unreachable!(),
            }
        }
        if let Some(fallback) = fallback
            && included.is_none_or(|labels| fallback.ids.iter().any(|id| labels.contains(id)))
        {
            let mut parser = Parser::new();
            parser.set_language(&fallback.language).unwrap();
            let mut cursor = QueryCursor::new();
            for (&blob, result) in blobs.iter().zip(&mut selected) {
                let bytes = sources[blob];
                let parse_started = Instant::now();
                let tree = parser.parse(bytes, None).unwrap();
                stages.parse += parse_started.elapsed();
                let mut found = cursor.matches(&fallback.query, tree.root_node(), bytes);
                while let Some(hit) = found.next() {
                    result.extend(hit.captures.iter().filter_map(|cap| {
                        let id = fallback.ids[cap.index as usize];
                        included
                            .is_none_or(|labels| labels.contains(&id))
                            .then_some((
                                id,
                                cap.node.start_byte() as u32,
                                cap.node.end_byte() as u32,
                            ))
                    }));
                }
                assert!(
                    !fallback.complete || !cursor.did_exceed_match_limit(),
                    "incomplete original fallback frontier on blob {blob}"
                );
            }
        }
        for row in &mut selected {
            row.sort_unstable();
            row.dedup();
        }
        selected
    }

    fn retain(&mut self, query: &Compiled) {
        if let Compiled::Indexed(arms, branches, _) = query {
            match self {
                Self::Graph(graph, strategy) => {
                    graph.retain(arms.iter().flat_map(|arm| {
                        let guarded =
                            (*strategy != GraphPlan::Leaf).then_some((&arm.rule, arm.climb));
                        let leaf = (*strategy != GraphPlan::Guarded).then_some((&arm.rule, 0));
                        [guarded, leaf].into_iter().flatten()
                    }));
                    graph.retain_branches(branches.iter().map(|arm| &arm.pattern));
                }
                Self::LivePrefix(paths, _) => paths.retain(arms.iter().map(|arm| &arm.rule)),
                _ => {}
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum CaptureRule {
    Indexed(u32, Vec<Label>, usize, Option<(String, usize)>),
    Native(String),
    Branch(String),
    Text(String),
}

type Definitions = BTreeMap<u32, Vec<CaptureRule>>;

impl Arm {
    fn definition(&self) -> CaptureRule {
        CaptureRule::Indexed(
            self.rule.name.unwrap(),
            self.rule.edges.clone(),
            self.climb,
            self.predicate
                .as_ref()
                .map(|predicate| (predicate.key.clone(), self.predicate_climb)),
        )
    }
}

impl BranchArm {
    fn definition(&self, slot: usize) -> CaptureRule {
        CaptureRule::Branch(format!("{slot}\t{}", self.key))
    }
}

impl Compiled {
    fn definitions(&self) -> Definitions {
        if let Self::Native(program) = self {
            return program
                .subset
                .as_ref()
                .map_or_else(Definitions::new, |subset| subset.definitions.clone());
        }
        let mut result = Definitions::new();
        if let Self::Indexed(arms, branches, fallback) = self {
            for arm in arms {
                for &capture in &arm.captures {
                    result.entry(capture).or_default().push(arm.definition());
                }
            }
            for arm in branches {
                for (slot, captures) in arm.captures.iter().enumerate() {
                    for &capture in captures {
                        result
                            .entry(capture)
                            .or_default()
                            .push(arm.definition(slot));
                    }
                }
            }
            if let Some(fallback) = fallback
                && let Some(source) = &fallback.original_source
            {
                for &capture in &fallback.ids {
                    result.entry(capture).or_default().push(CaptureRule::Native(source.clone()));
                }
            }
        }
        for group in result.values_mut() {
            group.sort_unstable();
            group.dedup();
        }
        result
    }
}

fn changed_labels(previous: &Definitions, next: &Definitions) -> BTreeSet<u32> {
    previous
        .keys()
        .chain(next.keys())
        .copied()
        .filter(|key| previous.get(key) != next.get(key))
        .collect()
}

#[derive(Default)]
struct CaptureDelta {
    definitions: Definitions,
    positions: BTreeMap<u32, Vec<Vec<Range>>>,
}

impl CaptureDelta {
    fn resident_bytes(&self) -> usize {
        self.positions.values().map(nested_vec_bytes).sum()
    }
    fn delta(
        &mut self,
        engine: &mut Engine,
        query: Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        stages: &mut NativeStages,
    ) -> (Changes, Duration, usize, usize) {
        let next = query.definitions();
        let changed = changed_labels(&self.definitions, &next);
        let reused = next.keys().filter(|key| !changed.contains(key)).count();
        self.definitions = next;
        let start = Instant::now();
        let hits = engine.select(&query, symbols, blobs, sources, Some(&changed), stages);
        let matched = start.elapsed();
        let mut indexed = BTreeMap::new();
        for (blob, row) in hits.into_iter().enumerate() {
            for (capture, low, high) in row {
                indexed
                    .entry(capture)
                    .or_insert_with(|| vec![Vec::new(); blobs.len()])[blob]
                    .push((low, high));
            }
        }
        let mut changes: Changes = vec![(Vec::new(), Vec::new()); blobs.len()];
        for &capture in &changed {
            let before = self.positions.remove(&capture);
            let after = indexed.remove(&capture);
            for (blob, row) in changes.iter_mut().enumerate() {
                let old = before
                    .as_ref()
                    .map_or(&[][..], |rows| rows[blob].as_slice());
                let new = after.as_ref().map_or(&[][..], |rows| rows[blob].as_slice());
                let (left, right) = range_change(old, new);
                row.0
                    .extend(left.into_iter().map(|(low, high)| (capture, low, high)));
                row.1
                    .extend(right.into_iter().map(|(low, high)| (capture, low, high)));
            }
            if let Some(after) = after {
                self.positions.insert(capture, after);
            }
        }
        (changes, matched, changed.len(), reused)
    }

    fn active_rows(&self, blobs: usize) -> Matches {
        let mut rows = vec![Vec::new(); blobs];
        for (&capture, ranges) in &self.positions {
            for (row, ranges) in rows.iter_mut().zip(ranges) {
                row.extend(ranges.iter().map(|&(start, end)| (capture, start, end)));
            }
        }
        rows
    }
}

fn nested_vec_bytes<T>(rows: &Vec<Vec<T>>) -> usize {
    rows.capacity() * std::mem::size_of::<Vec<T>>()
        + rows
            .iter()
            .map(|row| row.capacity() * std::mem::size_of::<T>())
            .sum::<usize>()
}

#[cfg(feature = "phase9-service")]
fn session_checkpoint(
    out: &mut BufWriter<File>,
    episode: isize,
    graph: &Factored,
    results: usize,
    delta: usize,
) {
    let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
    let get_kib = |field: &str| {
        status
            .lines()
            .find_map(|line| {
                line.strip_prefix(field)?
                    .split_whitespace()
                    .next()?
                    .parse::<usize>()
                    .ok()
            })
            .unwrap_or(0)
    };
    let [plans, branches, local, suffixes] = graph.session_query_bytes();
    writeln!(
        out,
        "{episode}\t{}\t{}\t{}\t{}\t{plans}\t{branches}\t{local}\t{suffixes}\t{results}\t{delta}",
        get_kib("VmRSS:"),
        get_kib("VmHWM:"),
        crate::service_memory::live(),
        crate::service_memory::peak(),
    )
    .unwrap();
    out.flush().unwrap();
}

#[derive(Default, PartialEq, Eq)]
struct ProjectionPolicy {
    internal: BTreeSet<u32>,
    guards: HashMap<u32, Vec<(u32, bool, bool)>>,
}

impl ProjectionPolicy {
    fn parse(policy: &str, names: &CaptureNames) -> Self {
        let mut plan = Self::default();
        for line in policy.lines() {
            let mut columns = line.split('\t');
            let finding = columns.next().unwrap();
            let binding = columns.next().unwrap();
            let Some(&guard) = names.ids.get(binding) else {
                continue;
            };
            plan.internal.insert(guard);
            if finding != "-"
                && let Some(&finding) = names.ids.get(finding)
            {
                let operator = columns.next().unwrap_or("deny");
                let required = matches!(operator, "require" | "contains");
                let contained = matches!(operator, "contains" | "not-contains");
                plan.guards
                    .entry(finding)
                    .or_default()
                    .push((guard, required, contained));
            }
        }
        plan
    }

    fn affected_findings(&self, changed: &mut BTreeSet<u32>) {
        let affected: Vec<_> = self
            .guards
            .iter()
            .filter(|(_, guards)| guards.iter().any(|&(id, _, _)| changed.contains(&id)))
            .map(|(&id, _)| id)
            .collect();
        changed.extend(affected);
    }

    fn changed_from(&self, before: &Self, changed: &mut BTreeSet<u32>) {
        self.affected_findings(changed);
        changed.extend(
            self.internal
                .symmetric_difference(&before.internal)
                .copied(),
        );
        changed.extend(
            self.guards
                .keys()
                .chain(before.guards.keys())
                .copied()
                .filter(|id| self.guards.get(id) != before.guards.get(id)),
        );
    }

    fn project(&self, rows: Matches) -> Matches {
        if self.internal.is_empty() {
            return rows;
        }
        rows.into_iter()
            .map(|row| {
                row.iter()
                    .filter(|&&(capture, start, end)| {
                        !self.internal.contains(&capture)
                            && self.guards.get(&capture).is_none_or(|conditions| {
                                conditions.iter().all(|&(guard, required, contained)| {
                                    let found = if contained {
                                        let first = row.partition_point(|&(name, lo, _)| {
                                            (name, lo) < (guard, start)
                                        });
                                        row[first..]
                                            .iter()
                                            .take_while(|&&(name, lo, _)| name == guard && lo < end)
                                            .any(|&(_, _, hi)| hi <= end)
                                    } else {
                                        row.binary_search(&(guard, start, end)).is_ok()
                                    };
                                    found == required
                                })
                            })
                    })
                    .copied()
                    .collect()
            })
            .collect()
    }
}

fn project_findings(rows: Matches, policy: &str, names: &CaptureNames) -> Matches {
    ProjectionPolicy::parse(policy, names).project(rows)
}

pub fn run(args: &[String]) {
    assert_eq!(
        args.len(),
        4,
        "usage: java-rewrite editor WORKLOAD RULES ENGINE OUTPUT"
    );
    let started = Instant::now();
    let input_path = Path::new(&args[0]);
    let streaming = args[2] == "streaming-native";
    let batched = args[2] == "batched-oracle";
    let workload = Workload::read_with_sources(input_path, !streaming && !batched);
    let rule_dir = Path::new(&args[1]);
    let rules = rules(rule_dir);
    let project = rules
        .iter()
        .any(|rule| rule.with_extension("project.tsv").exists());
    let edit_types = fs::read_to_string(rule_dir.join("episode_edits.txt")).unwrap_or_default();
    let edit_types: Vec<_> = edit_types.lines().collect();
    let incremental = args[2].ends_with("-incremental")
        || matches!(
            args[2].as_str(),
            "compact-paths" | "compact-paths-phase10" | "cached-native" | "streaming-native"
        );
    let guard_delta = match args[2].as_str() {
        "graph-guard-delta-scoped-incremental" => Some(GuardDeltaMode::Scoped),
        "graph-guard-delta-relational-incremental" | "paths-guard-delta-relational-incremental" => {
            Some(GuardDeltaMode::Relational)
        }
        _ => None,
    };
    let pair_branches = matches!(
        args[2].as_str(),
        "graph-positive-delta-paired-incremental"
            | "paths-positive-delta-paired-incremental"
            | "graph-positive-delta-persistent-incremental"
    );
    let positive_delta = match args[2].as_str() {
        "graph-positive-delta-scoped-incremental"
        | "paths-positive-delta-scoped-incremental"
        | "paths-positive-delta-paired-incremental"
        | "graph-positive-delta-persistent-incremental"
        | "graph-positive-delta-paired-incremental" => Some(SupportLookup::Scoped),
        "graph-positive-delta-relational-incremental"
        | "paths-positive-delta-relational-incremental" => Some(SupportLookup::Relational),
        _ => None,
    };
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let mut engine = match args[2].as_str() {
        "graph" | "graph-incremental" => {
            Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Guarded)
        }
        "graph-phase10-incremental"
        | "graph-phase10-fresh-incremental"
        | "graph-guard-delta-scoped-incremental"
        | "graph-guard-delta-relational-incremental"
        | "graph-positive-delta-scoped-incremental"
        | "graph-positive-delta-paired-incremental"
        | "graph-positive-delta-persistent-incremental"
        | "graph-positive-delta-relational-incremental" => {
            Engine::Graph(Factored::session(), GraphPlan::PushdownLexical)
        }
        "graph-session-incremental" => Engine::Graph(Factored::session(), GraphPlan::Guarded),
        "graph-session-pushdown-incremental" => {
            Engine::Graph(Factored::session(), GraphPlan::Pushdown)
        }
        "graph-pushdown-incremental" => {
            Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Pushdown)
        }
        "graph-leaf" | "graph-leaf-incremental" => {
            Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Leaf)
        }
        "graph-fused" | "graph-fused-incremental" => {
            Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Fused)
        }
        "graph-fallback" => Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Fallback),
        "graph-no-query-reuse-incremental" => {
            Engine::Graph(Factored::budget(8 * 1024 * 1024), GraphPlan::Fresh)
        }
        mode if mode.starts_with("graph-local-") => {
            let (kib, policy) = mode
                .trim_start_matches("graph-local-")
                .split_once('-')
                .unwrap();
            let shared = match policy {
                "first" => false,
                "shared" => true,
                _ => panic!("unknown branch plan policy {policy}"),
            };
            let mut graph = Factored::budget(8 * 1024 * 1024);
            graph.set_branch_limit(kib.parse::<usize>().unwrap() * 1024, shared);
            Engine::Graph(graph, GraphPlan::Guarded)
        }
        "paths" | "paths-incremental" => Engine::Prefix(CachedPaths::new(8 * 1024 * 1024), false),
        "paths-fused" | "paths-fused-incremental" => {
            Engine::Prefix(CachedPaths::new(8 * 1024 * 1024), true)
        }
        "compact-paths"
        | "compact-paths-phase10"
        | "paths-guard-delta-relational-incremental"
        | "paths-positive-delta-scoped-incremental"
        | "paths-positive-delta-paired-incremental"
        | "paths-positive-delta-relational-incremental" => {
            let mut paths = CachedPaths::new(8 * 1024 * 1024);
            paths.index.compact_occurrences = true;
            paths.index.literal_files = (args[2] != "compact-paths").then(LiteralFiles::default);
            Engine::Prefix(paths, true)
        }
        "oracle" | "batched-oracle" => Engine::Native(NativeTrees::default(), false),
        "cached-native" | "sharing-native-incremental" | "native-incremental" => {
            Engine::Native(NativeTrees::default(), true)
        }
        "streaming-native" => Engine::Native(NativeTrees::streaming(input_path, &language), true),
        other => panic!("unknown editor engine {other}"),
    };
    if args[2] == "graph-positive-delta-persistent-incremental"
        && let Engine::Graph(graph, _) = &mut engine
    {
        graph.enable_persistent_pair();
    }
    engine.enable_ordered_children(
        pair_branches || rules.iter().any(|rule| has_ordered_children(rule)),
    );
    let out = Path::new(&args[3]);
    fs::create_dir_all(out).unwrap();
    let input = started.elapsed();
    let mut parser = Parser::new();
    parser.set_language(&language).unwrap();
    let mut parse = Duration::ZERO;
    let mut index = Duration::ZERO;
    let mut symbols = Symbols::default();
    let mut head_load = Duration::ZERO;
    let mut captures = CaptureNames::default();
    let mut oracle = batched.then(|| {
        BatchOracle::evaluate(
            input_path,
            &rules,
            workload.sources.len(),
            &language,
            &mut captures,
        )
    });
    if let Some(oracle) = &oracle {
        parse = oracle.parse;
        head_load = oracle.load;
    } else if args[2] == "sharing-native-incremental" {
        let Engine::Native(trees, _) = &mut engine else {
            unreachable!()
        };
        let start = Instant::now();
        trees.cached = incremental_history(&workload, &mut parser);
        parse = start.elapsed();
    } else if let Engine::Native(trees, _) = &mut engine
        && streaming
    {
        trees.read_head(&workload.head_blobs());
        let stages = std::mem::take(&mut trees.stages);
        parse += stages.parse;
        head_load += stages.load;
    } else {
        for source in &workload.sources {
            let start = Instant::now();
            let tree = parser.parse(source, None).unwrap();
            parse += start.elapsed();
            let start = Instant::now();
            engine.import(tree, &mut symbols);
            index += start.elapsed();
        }
    }
    let start = Instant::now();
    engine.finish();
    let auxiliary = start.elapsed();
    index += auxiliary;
    let (nodes, records) = engine.sizes();
    let [occurrences, spans, postings, overflow, paths] = engine.occurrence_payload();
    fs::write(out.join("build.tsv"), format!(
        "input_s\tbuild_s\tparse_s\tindex_s\tnames\tedge_labels\tindex_nodes\tindex_records\tauxiliary_s\tbuild_load_s\toccurrence_bytes\tspan_bytes\tposting_bytes\toverflow_bytes\tpath_dictionary_bytes\n{:.9}\t{:.9}\t{:.9}\t{:.9}\t{}\t{}\t{nodes}\t{records}\t{:.9}\t{:.9}\t{occurrences}\t{spans}\t{postings}\t{overflow}\t{paths}\n",
        input.as_secs_f64(), (parse + index + head_load).as_secs_f64(), parse.as_secs_f64(), index.as_secs_f64(),
        symbols.kinds.len(), symbols.labels.len(),
        auxiliary.as_secs_f64(), head_load.as_secs_f64(),
    )).unwrap();
    let mut timing = BufWriter::new(File::create(out.join("episodes.tsv")).unwrap());
    let mut signed = BufWriter::new(File::create(out.join("signed.tsv")).unwrap());
    let mut history = BufWriter::new(File::create(out.join("history.tsv")).unwrap());
    writeln!(timing, "episode\trule\tedit\tcompile_s\tdifference_s\twrite_s\tremoved\tadded\tmemo_entries\tmatch_s\tsubtract_s\tchanged_labels\treused_labels\tbranch_local_bytes\tbranch_peak_scratch_bytes\tbranch_memo_hits\tparse_s\tblob_load_s\tsuffix_hits\tcross_rule_suffix_hits\tcross_rule_branch_hits\tavoided_reverse_edges\tshape_evaluations\tavoided_shape_evaluations\tguard_candidate_files\tlexical_file_skips\tpositive_positions\tguard_positions\tscope_keys_read\tfinding_keys_probed\twitness_keys_probed\tdirect_guard_delta\tdirect_positive_delta\tremoved_arm_positions\tadded_arm_positions\tsupport_candidate_blobs\tsupport_candidate_keys\tretained_support_positions\tpreserved_by_shared_support\tlayout_child_starts\tlayout_ranges\tpath_occurrence_ranges\tdirect_paired_branch\tpaired_shape_states\tpaired_delta_shapes\tpaired_reachable_shapes\tpaired_occurrence_states").unwrap();
    writeln!(history, "episode\tcommit\tremoved\tadded").unwrap();
    let mut previous = vec![Vec::new(); workload.sources.len()];
    let mut previous_findings =
        (project && !engine.pushes_guards()).then(|| vec![Vec::new(); workload.sources.len()]);
    let blobs: Vec<_> = (0..workload.sources.len()).collect();
    let sources: Vec<_> = workload.sources.iter().map(Vec::as_slice).collect();
    let mut capture_delta = CaptureDelta::default();
    let mut visible_definitions = Definitions::new();
    let mut visible_policy = ProjectionPolicy::default();
    let mut previous_query = None;
    #[cfg(feature = "phase9-service")]
    let mut profile = match &engine {
        Engine::Graph(graph, _) if std::env::var_os("ASTDAG_SESSION_PROFILE").is_some() => {
            let mut log = BufWriter::new(File::create(out.join("memory.tsv")).unwrap());
            let [shapes, layouts, reverse] = graph.session_index_bytes();
            fs::write(
                out.join("index-memory.tsv"),
                format!(
                    "shape_bytes\tlayout_bytes\treverse_bytes\n{shapes}\t{layouts}\t{reverse}\n"
                ),
            )
            .unwrap();
            writeln!(log, "episode\trss_kib\thigh_water_rss_kib\trust_live_bytes\trust_peak_bytes\tpath_plan_bytes\tbranch_bitmap_bytes\tbranch_local_bytes\tsuffix_bytes\tcurrent_result_bytes\tdelta_bytes").unwrap();
            session_checkpoint(&mut log, -1, graph, 0, 0);
            Some(log)
        }
        _ => None,
    };
    for (episode, file) in rules.iter().enumerate() {
        position_work::take();
        let start = Instant::now();
        if let Engine::Graph(graph, mode) = &mut engine {
            if *mode == GraphPlan::Fresh || args[2] == "graph-phase10-fresh-incremental" {
                graph.discard_query_memos();
            }
            graph.begin_rule_epoch(episode);
        }
        let query = (!batched).then(|| engine.compile(file, &language, &symbols, &mut captures));
        let mut compile = start.elapsed();
        let start = Instant::now();
        let mut native = NativeStages::default();
        let (mut delta, matched, changed, reused) = if let Some(oracle) = &mut oracle {
            let program = &mut oracle.programs[oracle.episodes[episode]];
            compile = std::mem::take(&mut program.compile);
            let matched = std::mem::take(&mut program.matched);
            let delta = previous
                .iter()
                .zip(&program.rows)
                .map(|(before, after)| range_change(before, after))
                .collect();
            previous.clone_from(&program.rows);
            (delta, matched, 0, 0)
        } else if project && engine.pushes_guards() {
            let policy = ProjectionPolicy::parse(&optional_arms(file, "project.tsv"), &captures);
            let query = query.unwrap();
            let next_definitions = query.definitions();
            let mut changed = changed_labels(&visible_definitions, &next_definitions);
            policy.changed_from(&visible_policy, &mut changed);
            let reused = next_definitions
                .keys()
                .filter(|id| !policy.internal.contains(id) && !changed.contains(id))
                .count();
            let changed_count = changed.len();
            let direct = guard_delta.and_then(|mode| {
                if matches!(query, Compiled::Indexed(_, _, None)) {
                    AddedDenials::between(
                        &visible_definitions,
                        &next_definitions,
                        &visible_policy,
                        &policy,
                    )
                    .map(|plan| (mode, plan))
                } else {
                    None
                }
            });
            let positive = positive_delta.and_then(|mode| {
                if edit_types.get(episode).copied() != Some("same-rule-edit") {
                    return None;
                }
                let started = Instant::now();
                let previous = previous_query.as_ref()?;
                let plan = PositiveDelta::between(
                    previous,
                    &query,
                    &visible_definitions,
                    &next_definitions,
                    &visible_policy,
                    &policy,
                )
                .or_else(|| {
                    pair_branches
                        .then(|| {
                            PositiveDelta::paired(
                                previous,
                                &query,
                                &visible_definitions,
                                &next_definitions,
                                &visible_policy,
                                &policy,
                            )
                        })
                        .flatten()
                });
                native.filtered_compile += started.elapsed();
                plan.map(|plan| (mode, plan))
            });
            let (delta, matched) = if let Some((mode, plan)) = positive {
                let delta = plan.apply(
                    mode,
                    &mut engine,
                    &query,
                    &symbols,
                    &blobs,
                    &sources,
                    &policy,
                    &mut previous,
                    &mut native,
                );
                (delta, start.elapsed())
            } else if let Some((mode, plan)) = direct {
                let delta = plan.apply(
                    mode,
                    &mut engine,
                    &query,
                    &symbols,
                    &blobs,
                    &sources,
                    &mut previous,
                    &mut native,
                );
                (delta, start.elapsed())
            } else {
                let next = engine.select_findings(
                    &query,
                    &symbols,
                    &blobs,
                    &sources,
                    &policy,
                    &captures,
                    Some(&changed),
                    &mut native,
                );
                let matched = start.elapsed();
                let delta = previous
                    .iter_mut()
                    .zip(next)
                    .map(|(old, mut new)| {
                        if old.is_empty() && new.is_empty() {
                            return (Vec::new(), Vec::new());
                        }
                        let before = old
                            .extract_if(.., |(id, _, _)| changed.contains(id))
                            .collect::<Vec<_>>();
                        let delta = range_change(&before, &new);
                        if old.is_empty() {
                            *old = new;
                        } else {
                            old.append(&mut new);
                            old.sort_unstable();
                        }
                        if old.is_empty() {
                            *old = Vec::new();
                        }
                        delta
                    })
                    .collect();
                (delta, matched)
            };
            visible_definitions = next_definitions;
            visible_policy = policy;
            if positive_delta.is_some() {
                previous_query = Some(query);
            }
            (delta, matched, changed_count, reused)
        } else if incremental {
            capture_delta.delta(
                &mut engine,
                query.unwrap(),
                &symbols,
                &blobs,
                &sources,
                &mut native,
            )
        } else {
            let next = engine.select(
                &query.unwrap(),
                &symbols,
                &blobs,
                &sources,
                None,
                &mut native,
            );
            let matched = start.elapsed();
            let delta = previous
                .iter()
                .zip(&next)
                .map(|(before, after)| range_change(before, after))
                .collect();
            previous = next;
            (delta, matched, 0, 0)
        };
        if let Some(previous_findings) = &mut previous_findings {
            let raw = if incremental {
                capture_delta.active_rows(blobs.len())
            } else {
                previous.clone()
            };
            let policy = optional_arms(file, "project.tsv");
            let next = project_findings(raw, &policy, &captures);
            delta = previous_findings
                .iter()
                .zip(&next)
                .map(|(old, new)| range_change(old, new))
                .collect();
            *previous_findings = next;
        }
        let difference = start.elapsed();
        let position_work = position_work::take();
        let paired_occurrence_states = native.paired_occurrence_states;
        let start = Instant::now();
        writeln!(signed, "E\t{episode}").unwrap();
        let (mut removed, mut added) = (0, 0);
        for (blob, (before, after)) in delta.iter().enumerate() {
            removed += before.len();
            added += after.len();
            for (sign, values) in [('-', before), ('+', after)] {
                for &(capture, low, high) in values {
                    writeln!(
                        signed,
                        "{sign}\t{blob}\t{}\t{low}\t{high}",
                        captures.names[capture as usize]
                    )
                    .unwrap();
                }
            }
        }
        write_history(&mut history, episode, &workload, &delta).unwrap();
        signed.flush().unwrap();
        history.flush().unwrap();
        let edit = if episode == 0 {
            "initial"
        } else {
            edit_types
                .get(episode)
                .copied()
                .unwrap_or("upstream-clauses")
        };
        let (local_bytes, scratch_bytes, local_hits, suffix_hits, memo_entries) = match &engine {
            Engine::Graph(graph, _) => {
                let (resident, scratch, hits) = graph.branch_usage();
                (
                    resident,
                    scratch,
                    hits,
                    graph.suffix_usage().0,
                    graph.query_memo_entries(),
                )
            }
            _ => (0, 0, 0, 0, 0),
        };
        let (cross_suffix, cross_branch, avoided_edges, shape_evaluations, avoided_shapes) =
            match &engine {
                Engine::Graph(graph, _) => graph.cross_rule_usage(),
                _ => (0, 0, 0, 0, 0),
            };
        writeln!(
            timing,
            "{episode}\t{}\t{edit}\t{:.9}\t{:.9}\t{:.9}\t{removed}\t{added}\t{memo_entries}\t{:.9}\t{:.9}\t{changed}\t{reused}\t{local_bytes}\t{scratch_bytes}\t{local_hits}\t{:.9}\t{:.9}\t{suffix_hits}\t{cross_suffix}\t{cross_branch}\t{avoided_edges}\t{shape_evaluations}\t{avoided_shapes}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{paired_occurrence_states}",
            file.file_name().unwrap().to_string_lossy(),
            (compile + native.filtered_compile).as_secs_f64(),
            difference.saturating_sub(native.filtered_compile).as_secs_f64(),
            start.elapsed().as_secs_f64(),
            matched.saturating_sub(native.filtered_compile + native.parse + native.load + native.projection).as_secs_f64(),
            (difference.saturating_sub(if batched { Duration::ZERO } else { matched }) + native.projection).as_secs_f64(),
            native.parse.as_secs_f64(),
            native.load.as_secs_f64(),
            native.guard_candidate_files,
            native.lexical_file_skips,
            native.positive_positions,
            native.guard_positions,
            native.scope_keys_read,
            native.finding_keys_probed,
            native.witness_keys_probed,
            u8::from(native.direct_guard_delta),
            u8::from(native.direct_positive_delta),
            native.removed_arm_positions,
            native.added_arm_positions,
            native.support_candidate_blobs,
            native.support_candidate_keys,
            native.retained_support_positions,
            native.preserved_by_shared_support,
            position_work.layout_child_starts,
            position_work.layout_ranges,
            position_work.path_occurrence_ranges,
            u8::from(native.direct_paired_branch),
            native.paired_shape_states,
            native.paired_delta_shapes,
            native.paired_reachable_shapes,
        )
        .unwrap();
        #[cfg(feature = "phase9-service")]
        if let (Some(log), Engine::Graph(graph, _)) = (&mut profile, &engine) {
            let results = nested_vec_bytes(&previous)
                + capture_delta.resident_bytes()
                + previous_findings.as_ref().map_or(0, nested_vec_bytes);
            let delta_bytes = delta.capacity()
                * std::mem::size_of::<(Vec<Capture>, Vec<Capture>)>()
                + delta
                    .iter()
                    .map(|(before, after)| {
                        (before.capacity() + after.capacity()) * std::mem::size_of::<Capture>()
                    })
                    .sum::<usize>();
            session_checkpoint(log, episode as isize, graph, results, delta_bytes);
        }
    }
}

fn incremental_history(workload: &Workload, parser: &mut Parser) -> Vec<Tree> {
    let mut active = vec![None; workload.files];
    let mut indexed: Vec<Option<Tree>> = vec![None; workload.sources.len()];
    for revision in &workload.versions {
        for &(file, blob) in &revision.updates {
            let previous: Option<usize> = std::mem::replace(&mut active[file], blob);
            let Some(blob) = blob else { continue };
            if indexed[blob].is_some() {
                continue;
            }
            let source = &workload.sources[blob];
            let mut old = previous.and_then(|id| indexed[id].clone());
            if let (Some(tree), Some(id)) = (&mut old, previous) {
                tree.edit(&edit(&workload.sources[id], source));
            }
            indexed[blob] = Some(parser.parse(source, old.as_ref()).unwrap());
        }
    }
    indexed
        .into_iter()
        .zip(&workload.sources)
        .map(|(tree, source)| tree.unwrap_or_else(|| parser.parse(source, None).unwrap()))
        .collect()
}

fn replace_file(
    active: &mut BTreeMap<u32, Vec<Range>>,
    hits: Vec<Capture>,
    included: Option<&BTreeSet<u32>>,
) -> (Vec<Capture>, Vec<Capture>) {
    let mut next = BTreeMap::<u32, Vec<Range>>::new();
    for (capture, low, high) in hits {
        next.entry(capture).or_default().push((low, high));
    }
    let all;
    let impacted = if let Some(included) = included {
        included
    } else {
        all = active
            .keys()
            .chain(next.keys())
            .copied()
            .collect::<BTreeSet<_>>();
        &all
    };
    let mut result = (Vec::new(), Vec::new());
    for &id in impacted {
        let old = active.remove(&id).unwrap_or_default();
        let new = next.remove(&id).unwrap_or_default();
        let (left, right) = range_change(&old, &new);
        result
            .0
            .extend(left.into_iter().map(|(lo, hi)| (id, lo, hi)));
        result
            .1
            .extend(right.into_iter().map(|(lo, hi)| (id, lo, hi)));
        if !new.is_empty() {
            active.insert(id, new);
        }
    }
    result
}

fn record_file_delta(
    changes: &mut BTreeMap<usize, (Vec<Capture>, Vec<Capture>)>,
    file: usize,
    delta: (Vec<Capture>, Vec<Capture>),
) {
    if delta.0.is_empty() && delta.1.is_empty() {
        return;
    }
    match changes.entry(file) {
        std::collections::btree_map::Entry::Vacant(slot) => {
            slot.insert(delta);
        }
        std::collections::btree_map::Entry::Occupied(mut slot) => {
            let prior = slot.get_mut();
            // Cancel opposite signs on the same byte key. Neither single-side
            // intermediate is written to the output stream.
            let (mut first_removed, mut second_added) = range_change(&prior.0, &delta.1);
            let (mut first_added, mut second_removed) = range_change(&prior.1, &delta.0);
            first_removed.append(&mut second_removed);
            first_added.append(&mut second_added);
            first_removed.sort_unstable();
            first_added.sort_unstable();
            if first_removed.is_empty() && first_added.is_empty() {
                slot.remove();
            } else {
                *prior = (first_removed, first_added);
            }
        }
    }
}

fn apply_files(
    engine: &mut Engine,
    query: &Compiled,
    symbols: &Symbols,
    files: &[(usize, usize)],
    sources: &[&[u8]],
    current: &mut [BTreeMap<u32, Vec<Range>>],
    included: Option<&BTreeSet<u32>>,
    changes: &mut BTreeMap<usize, (Vec<Capture>, Vec<Capture>)>,
    native: &mut NativeStages,
    matched: &mut Duration,
    projection: Option<(&ProjectionPolicy, &CaptureNames)>,
) {
    if files.is_empty() || included.is_some_and(BTreeSet::is_empty) {
        return;
    }
    let blobs: Vec<_> = files.iter().map(|&(_, blob)| blob).collect();
    let start = Instant::now();
    let matches = if let Some((policy, names)) = projection {
        engine.select_findings(
            query, symbols, &blobs, sources, policy, names, included, native,
        )
    } else {
        engine.select(query, symbols, &blobs, sources, included, native)
    };
    *matched += start.elapsed();
    for (&(file, _), hits) in files.iter().zip(matches) {
        let delta = replace_file(&mut current[file], hits, included);
        record_file_delta(changes, file, delta);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OnlineOrder {
    Fused,
    CodeFirst,
    QueryFirst,
}

enum OnlineRuleDelta {
    Denial(GuardDeltaMode, AddedDenials),
    Positive(SupportLookup, PositiveDelta),
}

fn apply_rule_files(
    plan: &OnlineRuleDelta,
    engine: &mut Engine,
    query: &Compiled,
    symbols: &Symbols,
    files: &[(usize, usize)],
    sources: &[&[u8]],
    current: &mut [BTreeMap<u32, Vec<Range>>],
    changes: &mut BTreeMap<usize, (Vec<Capture>, Vec<Capture>)>,
    native: &mut NativeStages,
    matched: &mut Duration,
    policy: &ProjectionPolicy,
) {
    let start = Instant::now();
    let deltas = match plan {
        OnlineRuleDelta::Denial(mode, plan) => plan
            .online_removals(
                *mode, engine, query, symbols, files, sources, current, native,
            )
            .into_iter()
            .map(|removed| (removed, Vec::new()))
            .collect(),
        OnlineRuleDelta::Positive(mode, plan) => {
            let blobs: Vec<_> = files.iter().map(|&(_, blob)| blob).collect();
            plan.deltas(
                *mode,
                engine,
                query,
                symbols,
                &blobs,
                sources,
                policy,
                |i, &(label, lo, hi)| {
                    current[files[i].0]
                        .get(&label)
                        .is_some_and(|keys| keys.binary_search(&(lo, hi)).is_ok())
                },
                native,
            )
        }
    };
    *matched += start.elapsed();
    for (&(file, _), delta) in files.iter().zip(deltas) {
        apply_signed_delta(&mut current[file], &delta);
        record_file_delta(changes, file, delta);
    }
}

fn apply_signed_delta(
    current: &mut BTreeMap<u32, Vec<Range>>,
    delta: &(Vec<Capture>, Vec<Capture>),
) {
    for group in delta.0.chunk_by(|previous, next| previous.0 == next.0) {
        let id = group[0].0;
        let keys = current.get_mut(&id).unwrap();
        keys.retain(|&(lo, hi)| group.binary_search(&(id, lo, hi)).is_err());
        if keys.is_empty() {
            current.remove(&id);
        }
    }
    for group in delta.1.chunk_by(|previous, next| previous.0 == next.0) {
        let id = group[0].0;
        let keys = current.entry(id).or_default();
        keys.extend(group.iter().map(|&(_, lo, hi)| (lo, hi)));
        keys.sort_unstable();
    }
}

type BilateralPrograms = [Vec<crate::rewrite_index::branches::ProjectedBranch>; 2];

#[path = "editor/bilateral_projected.rs"]
mod bilateral_projected;
use bilateral_projected::{BilateralProbe, ProjectedFiles};

fn apply_bilateral_files(
    engine: &mut Engine,
    query: &Compiled,
    programs: &BilateralPrograms,
    symbols: &Symbols,
    files: &mut Vec<(usize, usize)>,
    previous: &[(usize, usize)],
    sources: &[&[u8]],
    current: &mut [BTreeMap<u32, Vec<Range>>],
    changes: &mut BTreeMap<usize, (Vec<Capture>, Vec<Capture>)>,
    stages: &mut NativeStages,
    matched: &mut Duration,
    live_roots: bool,
) {
    let Engine::Graph(graph, _) = engine else {
        return;
    };
    let start = Instant::now();
    let old: BTreeMap<_, _> = previous.iter().copied().collect();
    let mut edits = Vec::new();
    files.retain(|&(file, blob)| {
        if let Some(&before) = old.get(&file) {
            edits.push((file, before, blob));
            false
        } else {
            true
        }
    });
    if edits.is_empty() {
        return;
    }
    let blobs: Vec<_> = edits.iter().map(|&(_, old, new)| (old, new)).collect();
    let (candidates, [skipped, seen]) = graph.paired_file_candidates(
        &programs[0],
        &programs[1],
        &symbols.labels,
        &blobs,
        live_roots,
    );
    stages.bilateral_files += edits.len();
    stages.bilateral_skipped_layouts += skipped;
    stages.bilateral_examined_layouts += seen;
    for ((file, _, blob), [mut removed, mut added]) in edits.into_iter().zip(candidates) {
        stages.bilateral_candidate_positions += removed.len() + added.len();
        let contains = |&(label, lo, hi): &Capture| {
            current[file]
                .get(&label)
                .is_some_and(|keys| keys.binary_search(&(lo, hi)).is_ok())
        };
        removed.retain(|key| contains(key) && added.binary_search(key).is_err());
        added.retain(|key| !contains(key));
        if !removed.is_empty() {
            // An occurrence skipped at the same byte position can still support
            // a key emitted by another occurrence with identical capture bounds.
            let labels = removed.iter().map(|key| key.0).collect();
            let supported = engine.select(query, symbols, &[blob], sources, Some(&labels), stages);
            removed.retain(|key| supported[0].binary_search(key).is_err());
        }
        let delta = (removed, added);
        apply_signed_delta(&mut current[file], &delta);
        record_file_delta(changes, file, delta);
    }
    *matched += start.elapsed();
}

pub fn run_online(args: &[String], original: bool) {
    assert_eq!(
        args.len(),
        5,
        "usage: java-rewrite editor-online WORKLOAD RULES ENGINE OUTPUT STRIDE"
    );
    let started = Instant::now();
    let gated = std::env::var_os("ASTDAG_ONLINE_STEP_GATE").is_some();
    let workload_path = Path::new(&args[0]);
    let workload = Workload::read_with_sources(workload_path, !gated);
    let mut blob_store = gated.then(|| BlobStore::open(workload_path));
    let arrived: Vec<OnceCell<Vec<u8>>> =
        if gated { (0..workload.sources.len()).map(|_| OnceCell::new()).collect() } else { Vec::new() };
    let schedule = rules(Path::new(&args[1]));
    let projected = schedule
        .iter()
        .any(|rule| rule.with_extension("project.tsv").exists());
    let stride: usize = args[4].parse().unwrap();
    assert!(stride > 0);
    let rule_steps = Path::new(&args[1]).join("episode_steps.txt");
    let rule_steps = if rule_steps.is_file() {
        let steps: Vec<usize> = fs::read_to_string(rule_steps)
            .unwrap()
            .lines()
            .map(|line| line.parse().unwrap())
            .collect();
        assert_eq!(steps.len(), schedule.len());
        assert_eq!(steps[0], 0);
        assert!(steps.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(
            steps
                .last()
                .is_some_and(|&step| step < workload.versions.len())
        );
        steps
    } else {
        (0..schedule.len()).map(|id| id * stride).collect()
    };
    let oracle = matches!(args[2].as_str(), "oracle" | "streaming-oracle");
    let active_view = args[2] == "dag-phase12-active-joint";
    let bilateral_live_roots = args[2] == "dag-phase13-bilateral-live";
    let bilateral_probe = match args[2].as_str() {
        "dag-phase17-demand" => BilateralProbe::Scoped,
        "dag-phase17-seeded" => BilateralProbe::Seeded,
        _ => BilateralProbe::Full,
    };
    let bilateral_projected =
        args[2] == "dag-phase14-bilateral" || bilateral_probe != BilateralProbe::Full;
    let bilateral =
        args[2] == "dag-phase13-bilateral" || bilateral_live_roots || bilateral_projected;
    let paired_positive = matches!(
        args[2].as_str(),
        "dag-phase12-joint"
            | "dag-phase12-code-first"
            | "dag-phase12-query-first"
            | "dag-phase12-active-joint"
            | "dag-phase13-persistent"
            | "dag-phase13-bilateral"
            | "dag-phase13-bilateral-live"
            | "dag-phase14-bilateral"
            | "dag-phase17-demand"
            | "dag-phase17-seeded"
            | "compact-paths-phase12-paired"
    );
    let positive_mode = paired_positive
        || matches!(
            args[2].as_str(),
            "dag-phase12-relation" | "compact-paths-phase12-relation"
        );
    let rule_edits = positive_mode.then(|| {
        fs::read_to_string(Path::new(&args[1]).join("episode_edits.txt")).unwrap_or_default()
    });
    let rule_edits: Vec<_> = rule_edits.as_deref().unwrap_or("").lines().collect();
    let direct_mode = match args[2].as_str() {
        "dag-phase11-joint"
        | "dag-phase12-joint"
        | "dag-phase12-active-joint"
        | "dag-phase13-persistent"
        | "dag-phase13-bilateral"
        | "dag-phase13-bilateral-live"
        | "dag-phase14-bilateral"
        | "dag-phase17-demand"
        | "dag-phase17-seeded" => Some((GuardDeltaMode::Scoped, OnlineOrder::Fused)),
        "dag-phase11-relation"
        | "compact-paths-phase11-relation"
        | "dag-phase12-relation"
        | "compact-paths-phase12-relation"
        | "compact-paths-phase12-paired" => Some((GuardDeltaMode::Relational, OnlineOrder::Fused)),
        "dag-phase11-code-first" | "dag-phase12-code-first" => {
            Some((GuardDeltaMode::Scoped, OnlineOrder::CodeFirst))
        }
        "dag-phase11-query-first" | "dag-phase12-query-first" => {
            Some((GuardDeltaMode::Scoped, OnlineOrder::QueryFirst))
        }
        _ => None,
    };
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let mut engine = match args[2].as_str() {
        "dag" => Engine::Graph(Factored::live(), GraphPlan::Guarded),
        "dag-phase12-active-joint" => {
            Engine::Graph(Factored::active_view(), GraphPlan::PushdownLexical)
        }
        "dag-phase10"
        | "dag-phase11-joint"
        | "dag-phase11-relation"
        | "dag-phase11-code-first"
        | "dag-phase11-query-first"
        | "dag-phase12-joint"
        | "dag-phase13-persistent"
        | "dag-phase13-bilateral"
        | "dag-phase13-bilateral-live"
        | "dag-phase14-bilateral"
        | "dag-phase17-demand"
        | "dag-phase17-seeded"
        | "dag-phase12-code-first"
        | "dag-phase12-query-first"
        | "dag-phase12-relation" => Engine::Graph(Factored::live(), GraphPlan::PushdownLexical),
        "dag-pushdown" => Engine::Graph(Factored::live(), GraphPlan::Pushdown),
        "dag-leaf" => Engine::Graph(Factored::live(), GraphPlan::Leaf),
        "dag-fused" => Engine::Graph(Factored::live(), GraphPlan::Fused),
        "paths" => Engine::LivePrefix(LivePaths::default(), false),
        "paths-fused" => Engine::LivePrefix(LivePaths::default(), true),
        "oracle" | "native" => Engine::Native(NativeTrees::default(), false),
        "streaming-oracle" => Engine::Native(NativeTrees::active_only(&language), false),
        "cached-native" | "native-incremental" => Engine::Native(NativeTrees::default(), true),
        "streaming-native" => Engine::Native(NativeTrees::active_only(&language), true),
        "compact-paths"
        | "compact-paths-phase10"
        | "compact-paths-phase11-relation"
        | "compact-paths-phase12-relation"
        | "compact-paths-phase12-paired" => {
            let mut paths = LivePaths::default();
            paths.index.compact_occurrences = true;
            paths.index.literal_files = (args[2] != "compact-paths").then(LiteralFiles::default);
            Engine::LivePrefix(paths, true)
        }
        other => panic!("unknown editor-online engine {other}"),
    };
    if (args[2] == "dag-phase13-persistent" || bilateral)
        && let Engine::Graph(graph, _) = &mut engine
    {
        graph.enable_persistent_pair();
    }
    engine.enable_ordered_children(
        gated || paired_positive || schedule.iter().any(|rule| has_ordered_children(rule)),
    );
    let out = Path::new(&args[3]);
    fs::create_dir_all(out).unwrap();
    let mut parser = Parser::new();
    parser.set_language(&language).unwrap();
    let mut signed = BufWriter::new(File::create(out.join("signed.tsv")).unwrap());
    let mut timing = BufWriter::new(File::create(out.join("commits.tsv")).unwrap());
    writeln!(timing, "commit\tclass\trule\tchanged_files\tnew_blobs\tnew_shapes\tparse_s\tindex_s\tcompile_s\tdifference_s\twrite_s\twall_s\tremoved\tadded\tchanged_labels\tmatch_s\tsubtract_s\tblob_load_s\tsuffix_hits\tmemo_entries\tguard_candidate_files\tlexical_file_skips\tpositive_positions\tguard_positions\tscope_keys_read\tfinding_keys_probed\twitness_keys_probed\tdirect_guard_delta\tserial_first_stage_keys\tdirect_positive_delta\tdirect_paired_branch\tremoved_arm_positions\tadded_arm_positions\tsupport_candidate_blobs\tsupport_candidate_keys\tretained_support_positions\tpreserved_by_shared_support\tpaired_shape_states\tpaired_delta_shapes\tpaired_reachable_shapes\tlayout_child_starts\tlayout_ranges\tpath_occurrence_ranges\tpaired_occurrence_states\tbilateral_files\tbilateral_skipped_layouts\tbilateral_examined_layouts\tbilateral_candidate_positions\tbilateral_scoped_files\tbilateral_positive_probes\tbilateral_seeded_positives").unwrap();
    fs::write(
        out.join("input.tsv"),
        format!("input_s\n{:.9}\n", started.elapsed().as_secs_f64()),
    )
    .unwrap();

    let mut symbols = Symbols::default();
    let mut names = CaptureNames::default();
    let mut query = None;
    let mut definitions = Definitions::new();
    let mut indexed = vec![None; workload.sources.len()];
    let mut sources: Vec<&[u8]> = Vec::new();
    let mut active: Vec<Option<usize>> = vec![None; workload.files];
    let mut trees: Vec<Option<Tree>> = vec![None; workload.files];
    let mut current = vec![BTreeMap::new(); workload.files];
    let pushed = projected && engine.pushes_guards();
    let mut visible = (projected && !pushed).then(|| vec![Vec::<Capture>::new(); workload.files]);
    let mut policy = String::new();
    let mut projection = ProjectionPolicy::default();
    let parses_on_update = gated && !matches!(&engine, Engine::Native(_, _));
    let mut gate = gated.then(|| std::io::stdin().lock());
    let mut request = String::new();
    for (step, revision) in workload.versions.iter().enumerate() {
        if let Some(input) = &mut gate {
            request.clear();
            if input.read_line(&mut request).unwrap() == 0 {
                break;
            }
        }
        let start = Instant::now();
        let rule_id = rule_steps.partition_point(|&rule_step| rule_step <= step) - 1;
        let swapped = rule_steps[rule_id] == step;
        let before_symbols = (symbols.kinds.len(), symbols.labels.len());
        let before_shapes = if let Engine::Graph(graph, _) = &engine {
            graph.dag.size().0
        } else {
            0
        };
        let known = sources.len();
        let mut parse = Duration::ZERO;
        let mut index = Duration::ZERO;
        let mut source_load = Duration::ZERO;
        let mut updated = Vec::new();
        let mut removed = Vec::new();
        let mut old_touched = Vec::new();
        let mut retired = Vec::new();
        let mut touched = BTreeSet::new();
        for &(file, blob) in &revision.updates {
            let previous = active[file];
            if active_view && let Some(blob) = previous {
                retired.push(indexed[blob].unwrap());
            }
            if swapped
                && (bilateral || matches!(direct_mode, Some((_, OnlineOrder::QueryFirst))))
                && let Some(blob) = previous
            {
                old_touched.push((file, indexed[blob].unwrap()));
            }
            active[file] = blob;
            touched.insert(file);
            let Some(blob) = blob else {
                trees[file] = None;
                removed.push(file);
                continue;
            };
            if let Some(id) = indexed[blob] {
                trees[file] = None;
                updated.push((file, id));
                continue;
            }
            let load_started = Instant::now();
            let source = if let Some(store) = &mut blob_store {
                arrived[blob].get_or_init(|| store.read(blob)).as_slice()
            } else {
                workload.sources[blob].as_slice()
            };
            source_load += load_started.elapsed();
            let parse_started = Instant::now();
            let mut old_tree = trees[file].take().filter(|_| !oracle);
            if let (Some(tree), Some(previous)) = (&mut old_tree, previous) {
                let original = if gated {
                    arrived[previous].get().unwrap()
                } else {
                    &workload.sources[previous]
                };
                tree.edit(&edit(original, source));
            }
            let tree = parser.parse(source, old_tree.as_ref()).unwrap();
            parse += parse_started.elapsed();
            let index_started = Instant::now();
            let id = sources.len();
            sources.push(source);
            indexed[blob] = Some(id);
            updated.push((file, id));
            // Indexes own the imported structure. Retain a transient CST for
            // edited files that may be edited again, rather than every file
            // installed at a subscription or checkpoint.
            if !oracle && (!parses_on_update || (step > 0 && previous.is_some())) {
                trees[file] = Some(tree.clone());
            }
            if let Engine::Native(trees, _) = &mut engine
                && let Some(stream) = &mut trees.streamed
            {
                stream.head.insert(id, (tree, Vec::new()));
            } else {
                engine.import(tree, &mut symbols);
            }
            index += index_started.elapsed();
        }
        if let Engine::Native(trees, _) = &mut engine
            && let Some(stream) = &mut trees.streamed
            && !revision.updates.is_empty()
        {
            let live: std::collections::HashSet<_> = active
                .iter()
                .flatten()
                .map(|&blob| indexed[blob].unwrap())
                .collect();
            stream.head.retain(|blob, _| live.contains(blob));
        }
        if sources.len() != known {
            let started_index = Instant::now();
            engine.finish();
            index += started_index.elapsed();
        }
        if active_view
            && !revision.updates.is_empty()
            && let Engine::Graph(graph, _) = &mut engine
        {
            let started_index = Instant::now();
            graph.update_active_roots(updated.iter().map(|&(_, blob)| blob), retired.into_iter());
            index += started_index.elapsed();
        }
        let new_shapes = if let Engine::Graph(graph, _) = &engine {
            graph.dag.size().0 - before_shapes
        } else {
            0
        };

        let compile = Instant::now();
        let mut changed = BTreeSet::new();
        let mut direct = None;
        let mut earlier = None;
        let mut paired_files = None;
        let mut projected_files = None;
        let mut policy_changed = false;
        if swapped && projected {
            let next_policy = optional_arms(&schedule[rule_id], "project.tsv");
            policy_changed = next_policy != policy;
            policy = next_policy;
        }
        if swapped && let Engine::Graph(graph, _) = &mut engine {
            graph.begin_rule_epoch(rule_id);
        }
        let new_symbols = before_symbols != (symbols.kinds.len(), symbols.labels.len());
        if swapped || new_symbols {
            let compile_query = |engine: &Engine, file: &Path, names: &mut CaptureNames| {
                engine.compile_contract(file, &language, &symbols, names, original)
            };
            let compiled = compile_query(&engine, &schedule[rule_id], &mut names);
            let next = compiled.definitions();
            if swapped {
                changed = changed_labels(&definitions, &next);
                if bilateral
                    && !old_touched.is_empty()
                    && !updated.is_empty()
                    && rule_edits.get(rule_id).copied() == Some("same-rule-edit")
                {
                    let next_policy = ProjectionPolicy::parse(&policy, &names);
                    if bilateral_projected {
                        let refreshed = new_symbols.then(|| {
                            compile_query(&engine, &schedule[rule_id - 1], &mut names)
                        });
                        if let Some(old) = refreshed.as_ref().or(query.as_ref()) {
                            projected_files =
                                ProjectedFiles::compile(old, &compiled, &projection, &next_policy);
                        }
                    } else if let Some(after) =
                        structural_projection(&compiled, &next, &next_policy)
                    {
                        let refreshed = new_symbols.then(|| {
                            compile_query(&engine, &schedule[rule_id - 1], &mut names)
                        });
                        if let Some(old) = refreshed.as_ref().or(query.as_ref()) {
                            let old_definitions = refreshed.as_ref().map(Compiled::definitions);
                            if let Some(before) = structural_projection(
                                old,
                                old_definitions.as_ref().unwrap_or(&definitions),
                                &projection,
                            ) {
                                paired_files = Some([before, after]);
                            }
                        }
                    }
                }
                if pushed {
                    let next_policy = ProjectionPolicy::parse(&policy, &names);
                    next_policy.changed_from(&projection, &mut changed);
                    if let Some((mode, order)) = direct_mode
                        && matches!(query.as_ref(), Some(Compiled::Indexed(_, _, None)))
                        && matches!(compiled, Compiled::Indexed(_, _, None))
                        && let Some(plan) =
                            AddedDenials::between(&definitions, &next, &projection, &next_policy)
                    {
                        direct = Some((order, OnlineRuleDelta::Denial(mode, plan)));
                        if order == OnlineOrder::CodeFirst {
                            let old_query = if new_symbols {
                                compile_query(&engine, &schedule[rule_id - 1], &mut names)
                            } else {
                                query.take().unwrap()
                            };
                            earlier = Some((old_query, std::mem::take(&mut projection)));
                        }
                    }
                    if direct.is_none()
                        && positive_mode
                        && let Some((_, order)) = direct_mode
                        && rule_edits.get(rule_id).copied() == Some("same-rule-edit")
                        && query.is_some()
                    {
                        let refreshed = new_symbols.then(|| {
                            compile_query(&engine, &schedule[rule_id - 1], &mut names)
                        });
                        let old = refreshed.as_ref().or(query.as_ref()).unwrap();
                        let refreshed_definitions = refreshed.as_ref().map(Compiled::definitions);
                        let old_definitions =
                            refreshed_definitions.as_ref().unwrap_or(&definitions);
                        let plan = PositiveDelta::between(
                            old,
                            &compiled,
                            old_definitions,
                            &next,
                            &projection,
                            &next_policy,
                        )
                        .or_else(|| {
                            if paired_positive {
                                PositiveDelta::paired(
                                    old,
                                    &compiled,
                                    old_definitions,
                                    &next,
                                    &projection,
                                    &next_policy,
                                )
                            } else {
                                None
                            }
                        });
                        if let Some(plan) = plan {
                            direct = Some((
                                order,
                                OnlineRuleDelta::Positive(SupportLookup::Relational, plan),
                            ));
                            if order == OnlineOrder::CodeFirst {
                                let old_query = refreshed.or_else(|| query.take()).unwrap();
                                earlier = Some((old_query, std::mem::take(&mut projection)));
                            }
                        }
                    }
                    projection = next_policy;
                }
            }
            definitions = next;
            if earlier.is_none() {
                engine.retain(&compiled);
            }
            query = Some(compiled);
        }
        let query = query.as_ref().unwrap();
        let compile = compile.elapsed();

        position_work::take();
        let difference = Instant::now();
        let mut native = NativeStages::default();
        let mut matched = Duration::ZERO;
        let mut changes = BTreeMap::new();
        let rebuilt = matches!(query, Compiled::Native(program) if program.subset.is_none());
        let direct_policy = &projection;
        let projection = pushed.then_some((&projection, &names));
        let active_files = |all| {
            active
                .iter()
                .enumerate()
                .filter_map(|(file, blob)| {
                    blob.filter(|_| all || !touched.contains(&file))
                        .map(|blob| (file, indexed[blob].unwrap()))
                })
                .collect::<Vec<_>>()
        };
        if let Some(programs) = &paired_files {
            apply_bilateral_files(
                &mut engine,
                query,
                programs,
                &symbols,
                &mut updated,
                &old_touched,
                &sources,
                &mut current,
                &mut changes,
                &mut native,
                &mut matched,
                bilateral_live_roots,
            );
        }
        if let Some(projected) = &projected_files {
            let started = Instant::now();
            projected.apply(
                &mut engine,
                query,
                &symbols,
                &mut updated,
                &old_touched,
                &sources,
                &mut current,
                &mut changes,
                direct_policy,
                &mut native,
                bilateral_probe,
            );
            matched += started.elapsed();
        }
        if let Some((order, plan)) = direct {
            if order == OnlineOrder::QueryFirst {
                let mut before = active_files(false);
                before.extend(old_touched);
                apply_rule_files(
                    &plan,
                    &mut engine,
                    query,
                    &symbols,
                    &before,
                    &sources,
                    &mut current,
                    &mut changes,
                    &mut native,
                    &mut matched,
                    direct_policy,
                );
                native.serial_first_stage_keys =
                    changes.values().map(|d| d.0.len() + d.1.len()).sum();
            }
            for file in removed {
                let delta = replace_file(&mut current[file], Vec::new(), None);
                record_file_delta(&mut changes, file, delta);
            }
            if let Some((old_query, old_policy)) = earlier {
                apply_files(
                    &mut engine,
                    &old_query,
                    &symbols,
                    &updated,
                    &sources,
                    &mut current,
                    None,
                    &mut changes,
                    &mut native,
                    &mut matched,
                    Some((&old_policy, &names)),
                );
                native.serial_first_stage_keys =
                    changes.values().map(|d| d.0.len() + d.1.len()).sum();
                let retain = Instant::now();
                engine.retain(query);
                let retained = retain.elapsed();
                native.filtered_compile += retained;
                matched += retained;
                apply_rule_files(
                    &plan,
                    &mut engine,
                    query,
                    &symbols,
                    &active_files(true),
                    &sources,
                    &mut current,
                    &mut changes,
                    &mut native,
                    &mut matched,
                    direct_policy,
                );
            } else {
                if order == OnlineOrder::Fused {
                    apply_rule_files(
                        &plan,
                        &mut engine,
                        query,
                        &symbols,
                        &active_files(false),
                        &sources,
                        &mut current,
                        &mut changes,
                        &mut native,
                        &mut matched,
                        direct_policy,
                    );
                }
                apply_files(
                    &mut engine,
                    query,
                    &symbols,
                    &updated,
                    &sources,
                    &mut current,
                    None,
                    &mut changes,
                    &mut native,
                    &mut matched,
                    projection,
                );
            }
        } else {
            for file in removed {
                changes.insert(file, replace_file(&mut current[file], Vec::new(), None));
            }
            if swapped && (rebuilt || !changed.is_empty()) {
                apply_files(
                    &mut engine,
                    query,
                    &symbols,
                    &active_files(false),
                    &sources,
                    &mut current,
                    (!rebuilt).then_some(&changed),
                    &mut changes,
                    &mut native,
                    &mut matched,
                    projection,
                );
            }
            apply_files(
                &mut engine,
                query,
                &symbols,
                &updated,
                &sources,
                &mut current,
                None,
                &mut changes,
                &mut native,
                &mut matched,
                projection,
            );
        }
        if let Some(visible) = &mut visible {
            let affected: Vec<_> = if policy_changed {
                active
                    .iter()
                    .enumerate()
                    .filter_map(|(file, blob)| {
                        (blob.is_some() || changes.contains_key(&file)).then_some(file)
                    })
                    .collect()
            } else {
                changes.keys().copied().collect()
            };
            let raw = affected
                .iter()
                .map(|&file| {
                    current[file]
                        .iter()
                        .flat_map(|(&capture, ranges)| {
                            ranges.iter().map(move |&(lo, hi)| (capture, lo, hi))
                        })
                        .collect()
                })
                .collect();
            let next = project_findings(raw, &policy, &names);
            changes.clear();
            for (file, after) in affected.into_iter().zip(next) {
                let delta = range_change(&visible[file], &after);
                visible[file] = after;
                if !delta.0.is_empty() || !delta.1.is_empty() {
                    changes.insert(file, delta);
                }
            }
        }
        let difference = difference.elapsed();
        let position_work = position_work::take();
        let paired_occurrence_states = native.paired_occurrence_states;
        let write = Instant::now();
        writeln!(signed, "C\t{}\t{rule_id}", revision.commit).unwrap();
        let (mut dropped, mut inserted) = (0, 0);
        for (file, (before, after)) in changes {
            dropped += before.len();
            inserted += after.len();
            for (sign, values) in [('-', before), ('+', after)] {
                for (capture, lo, hi) in values {
                    writeln!(
                        signed,
                        "{sign}\t{file}\t{}\t{lo}\t{hi}",
                        names.names[capture as usize]
                    )
                    .unwrap();
                }
            }
        }
        signed.flush().unwrap();
        let class = match (step, swapped, revision.updates.is_empty()) {
            (0, _, _) => "initial",
            (_, true, true) => "rule",
            (_, true, false) => "joint",
            (_, false, true) => "idle",
            _ => "code",
        };
        let (suffix_hits, memo_entries) = match &engine {
            Engine::Graph(graph, _) => (graph.suffix_usage().0, graph.query_memo_entries()),
            _ => (0, 0),
        };
        writeln!(timing, "{}\t{class}\t{rule_id}\t{}\t{}\t{new_shapes}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{dropped}\t{inserted}\t{}\t{:.9}\t{:.9}\t{:.9}\t{suffix_hits}\t{memo_entries}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{paired_occurrence_states}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            revision.commit, revision.updates.len(), sources.len() - known, (parse + native.parse).as_secs_f64(), index.as_secs_f64(),
            (compile + native.filtered_compile).as_secs_f64(), difference.saturating_sub(native.filtered_compile).as_secs_f64(), write.elapsed().as_secs_f64(), start.elapsed().as_secs_f64(), changed.len(),
            matched.saturating_sub(native.filtered_compile + native.parse + native.load + native.projection).as_secs_f64(), (difference.saturating_sub(matched) + native.projection).as_secs_f64(), (source_load + native.load).as_secs_f64(),
            native.guard_candidate_files, native.lexical_file_skips,
            native.positive_positions, native.guard_positions, native.scope_keys_read,
            native.finding_keys_probed, native.witness_keys_probed, u8::from(native.direct_guard_delta),
            native.serial_first_stage_keys,
            u8::from(native.direct_positive_delta), u8::from(native.direct_paired_branch),
            native.removed_arm_positions, native.added_arm_positions, native.support_candidate_blobs,
            native.support_candidate_keys, native.retained_support_positions, native.preserved_by_shared_support,
            native.paired_shape_states, native.paired_delta_shapes, native.paired_reachable_shapes,
            position_work.layout_child_starts, position_work.layout_ranges, position_work.path_occurrence_ranges,
            native.bilateral_files, native.bilateral_skipped_layouts, native.bilateral_examined_layouts, native.bilateral_candidate_positions,
            native.bilateral_scoped_files, native.bilateral_positive_probes, native.bilateral_seeded_positives,
        ).unwrap();
        if gate.is_some() {
            timing.flush().unwrap();
            let mut response = std::io::stdout().lock();
            writeln!(response, "step\t{step}").unwrap();
            response.flush().unwrap();
        }
    }
}
