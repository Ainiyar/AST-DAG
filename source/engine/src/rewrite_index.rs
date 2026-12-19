use std::{
    cmp::Reverse as Min,
    collections::{BinaryHeap, HashMap, HashSet},
    hash::{BuildHasher, RandomState},
    mem::{size_of, size_of_val},
    rc::Rc,
};

use hashbrown::{HashMap as InternMap, hash_map::RawEntryMut};
use streaming_iterator::StreamingIterator;
use tree_sitter::{Node, Query, QueryCursor, Tree, TreeCursor};

use crate::path_rule::{Label, Selector};

#[path = "rewrite_index/branches.rs"]
pub mod branches;
#[path = "rewrite_index/scoped.rs"]
mod scoped;
pub use scoped::{AnchoredGuards, LayoutScope};
#[path = "rewrite_index/position_work.rs"]
pub(crate) mod position_work;
use position_work::{layout_range, layout_start, occurrence_range};

pub type Range = (u32, u32);
pub type Delta = (Vec<Range>, Vec<Range>);

pub fn range_change<T: Ord + Copy>(before: &[T], after: &[T]) -> (Vec<T>, Vec<T>) {
    let (mut left, mut right) = (0, 0);
    let (mut removed, mut added) = (Vec::new(), Vec::new());
    while let (Some(&old), Some(&new)) = (before.get(left), after.get(right)) {
        match old.cmp(&new) {
            std::cmp::Ordering::Less => {
                removed.push(old);
                left += 1;
            }
            std::cmp::Ordering::Equal => {
                left += 1;
                right += 1;
            }
            std::cmp::Ordering::Greater => {
                added.push(new);
                right += 1;
            }
        }
    }
    removed.extend_from_slice(&before[left..]);
    added.extend_from_slice(&after[right..]);
    (removed, added)
}

#[derive(Default)]
pub struct Symbols {
    pub names: HashMap<String, u32>,
    pub labels: Vec<Label>,
    pub kinds: HashSet<u16>,
    label_ids: HashMap<Label, u32>,
}

impl Symbols {
    fn name(&mut self, value: &str) -> u32 {
        if let Some(&id) = self.names.get(value) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.insert(value.into(), id);
        id
    }

    fn label(&mut self, label: Label) -> u32 {
        *self.label_ids.entry(label).or_insert_with(|| {
            let id = self.labels.len() as u32;
            self.labels.push(label);
            id
        })
    }
}

#[derive(Clone, Copy)]
struct Edge {
    child: usize,
    label: u32,
}

struct Raw<'tree> {
    syntax: Node<'tree>,
    site: Option<u32>,
    edges: Vec<Edge>,
}

pub struct Projection<'tree> {
    nodes: Vec<Raw<'tree>>,
    root: Option<usize>,
    syntax_sites: bool,
}

fn ensure<'tree>(
    syntax: Node<'tree>,
    root: Node<'tree>,
    nodes: &mut Vec<Raw<'tree>>,
    ids: &mut HashMap<Node<'tree>, usize>,
) -> usize {
    if let Some(&id) = ids.get(&syntax) {
        return id;
    }
    if syntax != root {
        ensure(syntax.parent().unwrap(), root, nodes, ids);
    }
    let id = nodes.len();
    nodes.push(Raw {
        syntax,
        site: None,
        edges: Vec::new(),
    });
    ids.insert(syntax, id);
    id
}

impl<'tree> Projection<'tree> {
    pub fn syntax(tree: &'tree Tree, symbols: &mut Symbols) -> Self {
        fn visit<'tree>(
            cursor: &mut TreeCursor<'tree>,
            nodes: &mut Vec<Raw<'tree>>,
            symbols: &mut Symbols,
        ) -> usize {
            let syntax = cursor.node();
            let kind = syntax.kind_id();
            symbols.kinds.insert(kind);
            let id = nodes.len();
            nodes.push(Raw {
                syntax,
                site: Some(u32::from(kind)),
                edges: Vec::with_capacity(syntax.child_count()),
            });
            if cursor.goto_first_child() {
                loop {
                    let field = cursor.field_id().map_or(0, |field| field.get());
                    let label = symbols.label(Label {
                        parent: kind,
                        child: cursor.node().kind_id(),
                        field,
                    });
                    let child = visit(cursor, nodes, symbols);
                    nodes[id].edges.push(Edge { child, label });
                    if !cursor.goto_next_sibling() {
                        break;
                    }
                }
                cursor.goto_parent();
            }
            id
        }
        let mut nodes = Vec::new();
        let root = visit(&mut tree.walk(), &mut nodes, symbols);
        Self {
            nodes,
            root: Some(root),
            syntax_sites: true,
        }
    }

    pub fn read(tree: &'tree Tree, source: &[u8], query: &Query, symbols: &mut Symbols) -> Self {
        Self::at(tree.root_node(), source, query, symbols)
    }

    fn at(root: Node<'tree>, source: &[u8], query: &Query, symbols: &mut Symbols) -> Self {
        let mut nodes = Vec::new();
        let mut ids = HashMap::new();
        let mut cursor = QueryCursor::new();
        let index_hit = query.capture_index_for_name("hit").unwrap();
        let index_name = query.capture_index_for_name("name").unwrap();
        let mut results = cursor.matches(query, root, source);
        while let Some(found) = results.next() {
            let hit = found
                .captures
                .iter()
                .find(|entry| entry.index == index_hit)
                .unwrap()
                .node;
            let name = found
                .captures
                .iter()
                .find(|entry| entry.index == index_name)
                .unwrap()
                .node;
            if let Ok(name) = name.utf8_text(source) {
                let site = ensure(hit, root, &mut nodes, &mut ids);
                nodes[site].site = Some(symbols.name(name));
            }
        }
        for raw in &mut nodes {
            let mut cursor = raw.syntax.walk();
            if !cursor.goto_first_child() {
                continue;
            }
            loop {
                let child = cursor.node();
                if let Some(&id) = ids.get(&child) {
                    let field = cursor.field_id().map_or(0, |field| field.get());
                    let label = symbols.label(Label {
                        parent: raw.syntax.kind_id(),
                        field,
                        child: child.kind_id(),
                    });
                    raw.edges.push(Edge { child: id, label });
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        Self {
            root: ids.get(&root).copied(),
            nodes,
            syntax_sites: false,
        }
    }
}

#[derive(Debug, Hash, PartialEq, Eq)]
struct Shape {
    site: Option<u32>,
    children: Box<[(u32, u32)]>,
}

struct Entry {
    shape: Rc<Shape>,
    candidates: u128,
}

#[derive(Debug, Hash, PartialEq, Eq)]
struct Layout {
    shape: u32,
    width: u32,
    children: Box<[(u32, u32)]>,
}

fn token_bit(id: u32) -> u128 {
    1 << (id % u128::BITS)
}

#[derive(Default)]
pub struct Dag {
    shapes: Vec<Entry>,
    ids: InternMap<Rc<Shape>, u32, RandomState>,
    layouts: Vec<Rc<Layout>>,
    layout_ids: InternMap<Rc<Layout>, u32, RandomState>,
    roots: Vec<Option<(u32, u32)>>,
    syntax_leaves: Vec<[u32; 32]>,
}

#[derive(Default)]
struct SyntaxScratch {
    edges: Vec<(u32, u32, u32)>,
    shapes: Vec<(u32, u32)>,
    layouts: Vec<(u32, u32)>,
}

struct Scope {
    id: usize,
    kind: u16,
    layout: Option<u32>,
    children: Vec<Self>,
}

#[derive(Default)]
pub struct Scopes(Option<Scope>);

impl Scopes {
    pub fn push(
        &mut self,
        dag: &mut Dag,
        tree: &Tree,
        source: &[u8],
        query: &Query,
        symbols: &mut Symbols,
        reuse: bool,
    ) -> usize {
        let root = tree.root_node();
        let old = self.0.take().filter(|_| reuse);
        let current = ScopeBuilder {
            dag,
            source,
            query,
            symbols,
        }
        .read(root, old);
        let id = dag.blobs();
        dag.roots.push(
            current
                .layout
                .map(|layout| (layout, root.start_byte() as u32)),
        );
        self.0 = Some(current);
        id
    }
}

struct ScopeBuilder<'a> {
    dag: &'a mut Dag,
    source: &'a [u8],
    query: &'a Query,
    symbols: &'a mut Symbols,
}

impl ScopeBuilder<'_> {
    fn read(&mut self, node: Node<'_>, old: Option<Scope>) -> Scope {
        let id = node.id();
        let kind = node.kind_id();
        let old = old.filter(|scope| scope.kind == kind);
        if old.as_ref().is_some_and(|scope| scope.id == id) {
            return old.unwrap();
        }
        if !matches!(
            node.kind(),
            "program"
                | "class_declaration"
                | "interface_declaration"
                | "enum_declaration"
                | "annotation_type_declaration"
                | "record_declaration"
                | "class_body"
                | "interface_body"
                | "enum_body"
                | "enum_body_declarations"
                | "annotation_type_body"
        ) {
            let projection = Projection::at(node, self.source, self.query, self.symbols);
            return Scope {
                id,
                kind,
                layout: self.dag.project(&projection).map(|entry| entry.0),
                children: Vec::new(),
            };
        }
        let mut old: Vec<_> = old
            .into_iter()
            .flat_map(|scope| scope.children)
            .map(Some)
            .collect();
        let ids: HashMap<_, _> = old
            .iter()
            .enumerate()
            .map(|(i, scope)| (scope.as_ref().unwrap().id, i))
            .collect();
        let mut cursor = node.walk();
        let mut nodes = Vec::new();
        if cursor.goto_first_child() {
            loop {
                let child = cursor.node();
                if child.is_named() || child.child_count() != 0 {
                    nodes.push((child, cursor.field_id().map_or(0, |field| field.get())));
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        // Reserve exact identities before pairing changed containers by position.
        let mut reused: Vec<_> = nodes
            .iter()
            .map(|(child, _)| ids.get(&child.id()).and_then(|&index| old[index].take()))
            .collect();
        let mut children = Vec::with_capacity(nodes.len());
        let mut layout_children = Vec::new();
        for (index, (child, field)) in nodes.into_iter().enumerate() {
            let previous = reused[index]
                .take()
                .or_else(|| old.get_mut(index).and_then(Option::take));
            let scope = self.read(child, previous);
            if let Some(layout) = scope.layout {
                let label = self.symbols.label(Label {
                    parent: kind,
                    field,
                    child: child.kind_id(),
                });
                layout_children.push((
                    label,
                    (child.start_byte() - node.start_byte()) as u32,
                    layout,
                ));
            }
            children.push(scope);
        }
        let layout = (!layout_children.is_empty())
            .then(|| self.dag.intern(None, 0, layout_children.into_iter()));
        Scope {
            id,
            kind,
            layout,
            children,
        }
    }
}

impl Dag {
    pub fn blobs(&self) -> usize {
        self.roots.len()
    }

    pub fn push(&mut self, projection: &Projection<'_>) {
        let root = self.project(projection);
        self.roots.push(root);
    }

    pub fn push_syntax(&mut self, tree: &Tree, symbols: &mut Symbols) {
        let mut cursor = tree.walk();
        let start = cursor.node().start_byte() as u32;
        let root = self.visit_syntax(&mut cursor, symbols, &mut SyntaxScratch::default());
        self.roots.push(Some((root, start)));
    }

    fn visit_syntax(
        &mut self,
        cursor: &mut TreeCursor<'_>,
        symbols: &mut Symbols,
        scratch: &mut SyntaxScratch,
    ) -> u32 {
        let node = cursor.node();
        let kind = node.kind_id();
        let start = node.start_byte();
        let width = (node.end_byte() - start) as u32;
        if !cursor.goto_first_child() {
            let lane = kind as usize;
            if lane < 1024 && width < 32 {
                if lane >= self.syntax_leaves.len() {
                    self.syntax_leaves
                        .resize((lane + 1).next_power_of_two(), [0; 32]);
                }
                let cached = self.syntax_leaves[lane][width as usize];
                if cached != 0 {
                    return cached - 1;
                }
                symbols.kinds.insert(kind);
                let id = self.intern_syntax(Some(u32::from(kind)), width, &[], &[]);
                self.syntax_leaves[lane][width as usize] = id + 1;
                return id;
            }
            symbols.kinds.insert(kind);
            return self.intern_syntax(Some(u32::from(kind)), width, &[], &[]);
        }
        symbols.kinds.insert(kind);
        let base = scratch.edges.len();
        loop {
            let child = cursor.node();
            let label = symbols.label(Label {
                parent: kind,
                child: child.kind_id(),
                field: cursor.field_id().map_or(0, |field| field.get()),
            });
            let relative = (child.start_byte() - start) as u32;
            let id = self.visit_syntax(cursor, symbols, scratch);
            scratch.edges.push((label, relative, id));
            if !cursor.goto_next_sibling() {
                break;
            }
        }
        cursor.goto_parent();
        scratch.shapes.clear();
        scratch.layouts.clear();
        for &(label, relative, id) in &scratch.edges[base..] {
            scratch
                .shapes
                .push((label, self.layouts[id as usize].shape));
            scratch.layouts.push((relative, id));
        }
        let layout = self.intern_syntax(
            Some(u32::from(kind)),
            width,
            &scratch.shapes,
            &scratch.layouts,
        );
        scratch.edges.truncate(base);
        layout
    }

    fn intern_syntax(
        &mut self,
        site: Option<u32>,
        width: u32,
        structure: &[(u32, u32)],
        offsets: &[(u32, u32)],
    ) -> u32 {
        let shape_hash = self.ids.hasher().hash_one((site, structure));
        let shape = match self.ids.raw_entry_mut().from_hash(shape_hash, |item| {
            item.site == site && &*item.children == structure
        }) {
            RawEntryMut::Occupied(item) => *item.get(),
            RawEntryMut::Vacant(item) => {
                let id = self.shapes.len() as u32;
                let shape = Rc::new(Shape {
                    site,
                    children: structure.into(),
                });
                let candidates = structure
                    .iter()
                    .fold(site.map_or(0, token_bit), |bits, &(_, child)| {
                        bits | self.shapes[child as usize].candidates
                    });
                self.shapes.push(Entry {
                    shape: shape.clone(),
                    candidates,
                });
                item.insert_hashed_nocheck(shape_hash, shape, id);
                id
            }
        };
        let layout_hash = self.layout_ids.hasher().hash_one((shape, width, offsets));
        match self
            .layout_ids
            .raw_entry_mut()
            .from_hash(layout_hash, |item| {
                item.shape == shape && item.width == width && &*item.children == offsets
            }) {
            RawEntryMut::Occupied(item) => *item.get(),
            RawEntryMut::Vacant(item) => {
                let id = self.layouts.len() as u32;
                let layout = Rc::new(Layout {
                    shape,
                    width,
                    children: offsets.into(),
                });
                self.layouts.push(layout.clone());
                item.insert_hashed_nocheck(layout_hash, layout, id);
                id
            }
        }
    }

    fn project(&mut self, projection: &Projection<'_>) -> Option<(u32, u32)> {
        let mut ids = vec![0; projection.nodes.len()];
        for (index, raw) in projection.nodes.iter().enumerate().rev() {
            let children = raw.edges.iter().map(|edge| {
                let relative =
                    projection.nodes[edge.child].syntax.start_byte() - raw.syntax.start_byte();
                (edge.label, relative as u32, ids[edge.child])
            });
            let width = raw.site.map_or(0, |_| raw.syntax.byte_range().len() as u32);
            ids[index] = self.intern(raw.site, width, children);
        }
        projection
            .root
            .map(|root| (ids[root], projection.nodes[root].syntax.start_byte() as u32))
    }

    fn intern(
        &mut self,
        site: Option<u32>,
        width: u32,
        children: impl Iterator<Item = (u32, u32, u32)>,
    ) -> u32 {
        let mut structure = Vec::with_capacity(children.size_hint().0);
        let mut offsets = Vec::with_capacity(children.size_hint().0);
        for (label, relative, id) in children {
            structure.push((label, self.layouts[id as usize].shape));
            offsets.push((relative, id));
        }
        let shape = Shape {
            site,
            children: structure.into_boxed_slice(),
        };
        let shape_id = if let Some(&id) = self.ids.get(&shape) {
            id
        } else {
            let candidates = shape
                .children
                .iter()
                .fold(site.map_or(0, token_bit), |bits, &(_, child)| {
                    bits | self.shapes[child as usize].candidates
                });
            let id = self.shapes.len() as u32;
            let shape = Rc::new(shape);
            self.shapes.push(Entry {
                shape: shape.clone(),
                candidates,
            });
            self.ids.insert(shape, id);
            id
        };
        let layout = Layout {
            shape: shape_id,
            width,
            children: offsets.into_boxed_slice(),
        };
        if let Some(&id) = self.layout_ids.get(&layout) {
            return id;
        }
        let id = self.layouts.len() as u32;
        let layout = Rc::new(layout);
        self.layouts.push(layout.clone());
        self.layout_ids.insert(layout, id);
        id
    }

    pub fn size(&self) -> (usize, usize) {
        (self.shapes.len(), self.layouts.len())
    }

    pub fn delta(&self, old: &Selector, new: &Selector) -> (Vec<Delta>, usize) {
        let mut evaluator = Difference {
            dag: self,
            old,
            new,
            memo: HashMap::new(),
        };
        let results = self
            .roots
            .iter()
            .map(|root| {
                let mut result = (Vec::new(), Vec::new());
                if let Some((layout, start)) = root {
                    evaluator.collect(*layout, *start, (0, 0), &mut result);
                }
                result.0.sort_unstable();
                result.0.dedup();
                result.1.sort_unstable();
                result.1.dedup();
                result
            })
            .collect();
        (results, evaluator.memo.len())
    }
}

fn selected(selector: &Selector, site: Option<u32>, state: u64) -> bool {
    site.is_some() && site == selector.name && selector.accepts(state)
}

fn sign(before: bool, after: bool) -> u8 {
    match (before, after) {
        (true, false) => 1,
        (false, true) => 2,
        _ => 0,
    }
}

struct Difference<'a> {
    dag: &'a Dag,
    old: &'a Selector,
    new: &'a Selector,
    memo: HashMap<(u32, u64, u64), u8>,
}

impl Difference<'_> {
    fn states(&self, state: (u64, u64), label: u32) -> (u64, u64) {
        (self.old.step(state.0, label), self.new.step(state.1, label))
    }

    fn site_sign(&self, site: Option<u32>, state: (u64, u64)) -> u8 {
        sign(
            selected(self.old, site, state.0),
            selected(self.new, site, state.1),
        )
    }

    fn support(&mut self, id: u32, state: (u64, u64)) -> u8 {
        let entry = &self.dag.shapes[id as usize];
        let possible = self.old.name.map_or(0, token_bit) | self.new.name.map_or(0, token_bit);
        if entry.candidates & possible == 0 {
            return 0;
        }
        if let Some(&value) = self.memo.get(&(id, state.0, state.1)) {
            return value;
        }
        let mut result = self.site_sign(entry.shape.site, state);
        for &(edge, child) in &entry.shape.children {
            result |= self.support(child, self.states(state, edge));
            if result == 3 {
                break;
            }
        }
        self.memo.insert((id, state.0, state.1), result);
        result
    }

    fn collect(&mut self, id: u32, offset: u32, state: (u64, u64), delta: &mut Delta) {
        let layout = &self.dag.layouts[id as usize];
        if self.support(layout.shape, state) == 0 {
            return;
        }
        let shape = &self.dag.shapes[layout.shape as usize].shape;
        let range = (offset, offset + layout.width);
        match self.site_sign(shape.site, state) {
            1 => delta.0.push(range),
            2 => delta.1.push(range),
            _ => {}
        }
        for (&(label, _), &(relative, child)) in shape.children.iter().zip(&layout.children) {
            self.collect(child, offset + relative, self.states(state, label), delta);
        }
    }
}

#[derive(Clone, Copy)]
struct Posting {
    bounds: Range,
    path: u32,
}

#[derive(Clone, Copy)]
struct Occurrence {
    bounds: Range,
    path: u32,
    parent: u32,
}

struct CompactOccurrence {
    start: u32,
    path: u16,
    width: u16,
    parent_delta: u16,
    span: u16,
}

#[derive(Default)]
struct OccurrenceOverflow {
    widths: Vec<(u32, u32)>,
    parents: Vec<(u32, u32)>,
    spans: Vec<(u32, u32)>,
    paths: Vec<(u32, u32)>,
}

impl OccurrenceOverflow {
    fn encode(column: &mut Vec<(u32, u32)>, id: u32, value: u32) -> u16 {
        if value < u32::from(u16::MAX) {
            return value as u16;
        }
        column.push((id, value));
        u16::MAX
    }

    fn decode(column: &[(u32, u32)], id: u32, value: u16) -> u32 {
        if value < u16::MAX {
            return u32::from(value);
        }
        column[column.binary_search_by_key(&id, |entry| entry.0).unwrap()].1
    }
}

struct CompactFile {
    nodes: Box<[CompactOccurrence]>,
    short_buckets: HashMap<u32, Box<[u16]>>,
    overflow: OccurrenceOverflow,
}

#[derive(Clone)]
enum OccurrenceIds<'a> {
    Short(std::slice::Iter<'a, u16>),
    Wide(std::slice::Iter<'a, u32>),
}

impl Iterator for OccurrenceIds<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        match self {
            Self::Short(ids) => ids.next().map(|&id| u32::from(id)),
            Self::Wide(ids) => ids.next().copied(),
        }
    }
}

impl<'a> OccurrenceIds<'a> {
    fn within(self, file: &OccurrenceFile, lo: u32, hi: u32) -> Self {
        match self {
            Self::Short(iter) => {
                let ids = iter.as_slice();
                let begin = ids.partition_point(|&id| file.start(id as usize) < lo);
                let end = ids.partition_point(|&id| file.start(id as usize) <= hi);
                Self::Short(ids[begin..end].iter())
            }
            Self::Wide(iter) => {
                let ids = iter.as_slice();
                let begin = ids.partition_point(|&id| file.start(id as usize) < lo);
                let end = ids.partition_point(|&id| file.start(id as usize) <= hi);
                Self::Wide(ids[begin..end].iter())
            }
        }
    }
}

#[derive(Default)]
struct OccurrenceFile {
    nodes: Vec<Occurrence>,
    by_kind: HashMap<u32, Vec<u32>>,
    subtree_ends: Vec<u32>,
    compact: Option<CompactFile>,
}

impl OccurrenceFile {
    fn path_id(&self, id: usize) -> u32 {
        self.compact.as_ref().map_or_else(
            || self.nodes[id].path,
            |file| OccurrenceOverflow::decode(&file.overflow.paths, id as u32, file.nodes[id].path),
        )
    }

    fn start(&self, id: usize) -> u32 {
        self.compact
            .as_ref()
            .map_or_else(|| self.nodes[id].bounds.0, |file| file.nodes[id].start)
    }

    fn pack(&mut self) {
        let mut overflow = OccurrenceOverflow::default();
        let encode = OccurrenceOverflow::encode;
        let spans = std::mem::take(&mut self.subtree_ends);
        let short_buckets = if self.nodes.len() <= usize::from(u16::MAX) + 1 {
            std::mem::take(&mut self.by_kind)
                .into_iter()
                .map(|(kind, bucket)| (kind, bucket.into_iter().map(|id| id as u16).collect()))
                .collect()
        } else {
            for bucket in self.by_kind.values_mut() {
                bucket.shrink_to_fit();
            }
            self.by_kind.shrink_to_fit();
            HashMap::new()
        };
        let nodes = std::mem::take(&mut self.nodes)
            .into_iter()
            .enumerate()
            .map(|(id, node)| {
                let id = id as u32;
                CompactOccurrence {
                    start: node.bounds.0,
                    path: encode(&mut overflow.paths, id, node.path),
                    width: encode(&mut overflow.widths, id, node.bounds.1 - node.bounds.0),
                    parent_delta: encode(&mut overflow.parents, id, id - node.parent),
                    span: spans
                        .get(id as usize)
                        .map_or(0, |&end| encode(&mut overflow.spans, id, end - id)),
                }
            })
            .collect();
        self.compact = Some(CompactFile {
            nodes,
            short_buckets,
            overflow,
        });
    }

    fn indices(&self, name: u32) -> OccurrenceIds<'_> {
        if let Some(bucket) = self
            .compact
            .as_ref()
            .and_then(|file| file.short_buckets.get(&name))
        {
            return OccurrenceIds::Short(bucket.iter());
        }
        OccurrenceIds::Wide(
            self.by_kind
                .get(&name)
                .map_or(&[][..], Vec::as_slice)
                .iter(),
        )
    }

    fn len(&self) -> usize {
        self.compact
            .as_ref()
            .map_or(self.nodes.len(), |file| file.nodes.len())
    }

    fn node(&self, id: usize) -> Occurrence {
        occurrence_range();
        if let Some(file) = &self.compact {
            let value = &file.nodes[id];
            let id = id as u32;
            let decode = OccurrenceOverflow::decode;
            let width = decode(&file.overflow.widths, id, value.width);
            Occurrence {
                bounds: (value.start, value.start + width),
                path: decode(&file.overflow.paths, id, value.path),
                parent: id - decode(&file.overflow.parents, id, value.parent_delta),
            }
        } else {
            self.nodes[id]
        }
    }

    fn subtree_end(&self, id: usize) -> usize {
        self.compact.as_ref().map_or_else(
            || self.subtree_ends[id] as usize,
            |file| {
                id + OccurrenceOverflow::decode(
                    &file.overflow.spans,
                    id as u32,
                    file.nodes[id].span,
                ) as usize
            },
        )
    }

    fn payload(&self) -> (usize, usize, usize, usize) {
        let kind = self
            .by_kind
            .values()
            .map(|bucket| bucket.capacity() * size_of::<u32>())
            .sum();
        match &self.compact {
            Some(file) => (
                size_of_val(&*file.nodes),
                0,
                kind + file
                    .short_buckets
                    .values()
                    .map(|bucket| size_of_val(&**bucket))
                    .sum::<usize>(),
                [
                    &file.overflow.widths,
                    &file.overflow.parents,
                    &file.overflow.spans,
                    &file.overflow.paths,
                ]
                .iter()
                .map(|column| column.capacity() * size_of::<(u32, u32)>())
                .sum(),
            ),
            None => (
                self.nodes.capacity() * size_of::<Occurrence>(),
                self.subtree_ends.capacity() * size_of::<u32>(),
                kind,
                0,
            ),
        }
    }

    fn positions(
        &self,
        name: Option<u32>,
        climb: usize,
        mut accepts: impl FnMut(u32) -> bool,
    ) -> Vec<Range> {
        let Some(name) = name else {
            return Vec::new();
        };
        self.indices(name)
            .filter_map(|id| {
                let mut node = self.node(id as usize);
                if !accepts(node.path) {
                    return None;
                }
                for _ in 0..climb {
                    node = self.node(node.parent as usize);
                }
                Some(node.bounds)
            })
            .collect()
    }

    fn projected(
        &self,
        name: Option<u32>,
        climbs: &[usize],
        mut accepts: impl FnMut(u32) -> bool,
    ) -> Vec<Vec<Range>> {
        let mut ranges = vec![Vec::new(); climbs.len()];
        let Some(name) = name else {
            return ranges;
        };
        for id in self.indices(name) {
            let mut node = self.node(id as usize);
            if !accepts(node.path) {
                continue;
            }
            let mut from = 0;
            for (&to, result) in climbs.iter().zip(&mut ranges) {
                for _ in from..to {
                    node = self.node(node.parent as usize);
                }
                result.push(node.bounds);
                from = to;
            }
        }
        ranges
    }
}

#[derive(Default)]
pub struct Paths {
    paths: Vec<(u32, u32)>,
    ids: HashMap<(u32, u32), u32>,
    files: Vec<HashMap<u32, Vec<Posting>>>,
    syntax: Vec<OccurrenceFile>,
    pub ordered_children: bool,
    pub compact_occurrences: bool,
    pub literal_files: Option<LiteralFiles>,
}

impl Paths {
    pub fn scoped_route(
        &self,
        blob: usize,
        rule: &Selector,
        scope: &LayoutScope,
        capture_climb: usize,
        predicate_climb: usize,
        mut emit: impl FnMut(Range, Range),
    ) {
        let Some(name) = rule.name else { return };
        let file = &self.syntax[blob];
        let postings = file.indices(name);
        if postings.clone().next().is_none() {
            return;
        }
        for (start, end) in scope.windows() {
            for id in postings.clone().within(file, start, end) {
                let terminal = file.node(id as usize);
                let mut path = terminal.path;
                // The compact executor uses interned ancestor paths. Test only
                // the adjacent suffix needed by the selector on this posting.
                let positive = if rule.ancestor.is_some() {
                    std::iter::successors(Some(path), |&id| {
                        (id != 0).then(|| self.paths[id as usize - 1].0)
                    })
                    .take_while(|&id| id != 0)
                    .any(|id| rule.mask(self.paths[id as usize - 1].1) != 0)
                } else {
                    rule.edges.iter().enumerate().rev().all(|(slot, _)| {
                        if path == 0 {
                            return false;
                        }
                        let (parent, label) = self.paths[path as usize - 1];
                        path = parent;
                        rule.mask(label) & (1 << slot) != 0
                    })
                };
                if positive == rule.negated {
                    continue;
                }
                let climb =
                    |levels| (0..levels).fold(terminal, |node, _| file.node(node.parent as usize));
                let capture = climb(capture_climb).bounds;
                if scope.contains(capture) {
                    let operand = if predicate_climb == capture_climb {
                        capture
                    } else {
                        climb(predicate_climb).bounds
                    };
                    emit(capture, operand);
                }
            }
        }
    }

    pub fn blobs(&self) -> usize {
        self.files.len() + self.syntax.len()
    }

    pub fn push(&mut self, projection: &Projection<'_>) {
        if projection.syntax_sites {
            self.push_syntax(projection);
            return;
        }
        let mut postings = HashMap::<u32, Vec<Posting>>::new();
        if let Some(root) = projection.root {
            let mut stack = vec![(root, 0)];
            while let Some((id, path)) = stack.pop() {
                let node = &projection.nodes[id];
                if let Some(name) = node.site {
                    postings.entry(name).or_default().push(Posting {
                        bounds: (
                            node.syntax.start_byte() as u32,
                            node.syntax.end_byte() as u32,
                        ),
                        path,
                    });
                }
                for edge in &node.edges {
                    let path = self.child_path(path, edge.label);
                    stack.push((edge.child, path));
                }
            }
        }
        for values in postings.values_mut() {
            values.sort_unstable_by_key(|value| value.bounds);
            values.dedup_by_key(|value| value.bounds);
        }
        self.files.push(postings);
    }

    fn child_path(&mut self, parent: u32, label: u32) -> u32 {
        *self.ids.entry((parent, label)).or_insert_with(|| {
            self.paths.push((parent, label));
            self.paths.len() as u32
        })
    }

    fn push_syntax(&mut self, projection: &Projection<'_>) {
        let mut file = OccurrenceFile::default();
        file.nodes.reserve_exact(projection.nodes.len());
        let mut stack = vec![(projection.root.unwrap(), 0, 0)];
        while let Some((raw, path, parent)) = stack.pop() {
            let node = &projection.nodes[raw];
            let id = file.nodes.len() as u32;
            file.nodes.push(Occurrence {
                bounds: (
                    node.syntax.start_byte() as u32,
                    node.syntax.end_byte() as u32,
                ),
                path,
                parent,
            });
            file.by_kind.entry(node.site.unwrap()).or_default().push(id);
            for edge in node.edges.iter().rev() {
                let path = self.child_path(path, edge.label);
                stack.push((edge.child, path, id));
            }
        }
        if self.ordered_children {
            file.subtree_ends = (1..=file.nodes.len() as u32).collect();
            for id in (1..file.nodes.len()).rev() {
                let parent = file.nodes[id].parent as usize;
                file.subtree_ends[parent] = file.subtree_ends[parent].max(file.subtree_ends[id]);
            }
        }
        if self.compact_occurrences {
            file.pack();
        }
        self.syntax.push(file);
    }

    pub fn occurrence_payload(&self) -> [usize; 5] {
        let mut total = [0; 5];
        for file in &self.syntax {
            let (records, spans, postings, overflow) = file.payload();
            total[0] += records;
            total[1] += spans;
            total[2] += postings;
            total[3] += overflow;
        }
        total[4] = self.paths.capacity() * size_of::<(u32, u32)>();
        total
    }

    pub fn size(&self) -> (usize, usize) {
        (
            self.paths.len(),
            self.files
                .iter()
                .flat_map(|file| file.values())
                .map(Vec::len)
                .sum::<usize>()
                + self.syntax.iter().map(OccurrenceFile::len).sum::<usize>(),
        )
    }

    pub fn delta(&self, old: &Selector, new: &Selector) -> (Vec<Delta>, usize) {
        let mut states = vec![(u64::MAX, 0); self.paths.len() + 1];
        states[0] = (0, 0);
        let mut visited = 1;
        let results = self.difference(old, new, |path| {
            let (left, right) = self.state(path, old, new, &mut states, &mut visited);
            (old.accepts(left), new.accepts(right))
        });
        (results, visited)
    }

    fn difference(
        &self,
        old: &Selector,
        new: &Selector,
        mut eligible: impl FnMut(u32) -> (bool, bool),
    ) -> Vec<Delta> {
        self.files
            .iter()
            .map(|file| {
                let mut result = (Vec::new(), Vec::new());
                if old.name == new.name {
                    for posting in entries(file, old) {
                        let (before, after) = eligible(posting.path);
                        match sign(before, after) {
                            1 => result.0.push(posting.bounds),
                            2 => result.1.push(posting.bounds),
                            _ => {}
                        }
                    }
                } else {
                    for posting in entries(file, old) {
                        if eligible(posting.path).0 {
                            result.0.push(posting.bounds);
                        }
                    }
                    for posting in entries(file, new) {
                        if eligible(posting.path).1 {
                            result.1.push(posting.bounds);
                        }
                    }
                }
                result
            })
            .collect()
    }

    pub fn select(&self, blob: usize, rule: &Selector, states: &mut Vec<u64>) -> Vec<Range> {
        if states.is_empty() {
            states.push(0);
        }
        states.resize(self.paths.len() + 1, u64::MAX);
        entries(&self.files[blob], rule)
            .iter()
            .filter(|posting| rule.accepts(self.single_state(posting.path, rule, states)))
            .map(|posting| posting.bounds)
            .collect()
    }

    fn single_state(&self, id: u32, rule: &Selector, states: &mut [u64]) -> u64 {
        if states[id as usize] == u64::MAX {
            let (parent, edge) = self.paths[id as usize - 1];
            states[id as usize] = rule.step(self.single_state(parent, rule, states), edge);
        }
        states[id as usize]
    }

    fn state(
        &self,
        path: u32,
        old: &Selector,
        new: &Selector,
        states: &mut [(u64, u64)],
        visited: &mut usize,
    ) -> (u64, u64) {
        let state = states[path as usize];
        if state.0 != u64::MAX {
            return state;
        }
        let (prefix, label) = self.paths[path as usize - 1];
        let parent = self.state(prefix, old, new, states, visited);
        let state = (old.step(parent.0, label), new.step(parent.1, label));
        states[path as usize] = state;
        *visited += 1;
        state
    }
}

pub struct CachedPaths {
    pub index: Paths,
    budget: Budget<PathContext, Vec<u64>>,
    previous: Option<(PathContext, Rc<Vec<u64>>)>,
}

#[derive(Default)]
pub struct LivePaths {
    pub index: Paths,
    plans: HashMap<PathContext, Vec<u64>>,
}

impl LivePaths {
    pub fn retain<'a>(&mut self, rules: impl Iterator<Item = &'a Selector>) {
        let keys: HashSet<_> = rules.map(PathContext::from).collect();
        self.plans.retain(|context, _| keys.contains(context));
    }

    pub fn positions(&mut self, rule: &Selector, blobs: &[usize], climb: usize) -> Vec<Vec<Range>> {
        let states = self.plans.entry(PathContext::from(rule)).or_default();
        if states.is_empty() {
            states.push(0);
        }
        states.resize(self.index.paths.len() + 1, u64::MAX);
        blobs
            .iter()
            .map(|&blob| {
                self.index.syntax[blob].positions(rule.name, climb, |path| {
                    rule.accepts(self.index.single_state(path, rule, states))
                })
            })
            .collect()
    }

    pub fn projected(
        &mut self,
        rule: &Selector,
        blobs: &[usize],
        climbs: &[usize],
    ) -> Vec<Vec<Vec<Range>>> {
        let states = self.plans.entry(PathContext::from(rule)).or_default();
        if states.is_empty() {
            states.push(0);
        }
        states.resize(self.index.paths.len() + 1, u64::MAX);
        blobs
            .iter()
            .map(|&blob| {
                self.index.syntax[blob].projected(rule.name, climbs, |path| {
                    rule.accepts(self.index.single_state(path, rule, states))
                })
            })
            .collect()
    }
}

#[derive(Clone, Hash, PartialEq, Eq)]
struct PathContext {
    edges: Vec<Label>,
    ancestor: Option<u16>,
}

impl From<&Selector> for PathContext {
    fn from(rule: &Selector) -> Self {
        Self {
            edges: rule.edges.clone(),
            ancestor: rule.ancestor,
        }
    }
}

impl CachedPaths {
    pub fn new(limit: usize) -> Self {
        Self {
            index: Paths::default(),
            budget: Budget::new(limit),
            previous: None,
        }
    }

    fn plan(&mut self, key: &PathContext, rule: &Selector) -> (Rc<Vec<u64>>, usize) {
        if key.edges.is_empty() && key.ancestor.is_none() {
            return (Rc::default(), 0);
        }
        if let Some(plan) = self.budget.get(key) {
            return (plan, 0);
        }
        let count = self.index.paths.len() + 1;
        let mut accepts = vec![0; count.div_ceil(64)];
        let mut states = Vec::with_capacity(count);
        states.push(0);
        if rule.accepts(0) != rule.negated {
            accepts[0] |= 1;
        }
        for (index, &(parent, edge)) in self.index.paths.iter().enumerate() {
            let state = rule.step(states[parent as usize], edge);
            states.push(state);
            let path = index + 1;
            if rule.accepts(state) != rule.negated {
                accepts[path / 64] |= 1 << (path % 64);
            }
        }
        let plan = Rc::new(accepts);
        self.budget.insert(
            key.clone(),
            plan.clone(),
            plan.capacity() * size_of::<u64>(),
        );
        (plan, count)
    }

    fn accepts(bits: &[u64], path: u32, rule: &Selector) -> bool {
        let path = path as usize;
        let positive = bits.is_empty() || bits[path / 64] & (1 << (path % 64)) != 0;
        positive != rule.negated
    }

    pub fn positions(&mut self, rule: &Selector, blobs: &[usize], climb: usize) -> Vec<Vec<Range>> {
        let (bits, _) = self.plan(&PathContext::from(rule), rule);
        blobs
            .iter()
            .map(|&blob| {
                self.index.syntax[blob]
                    .positions(rule.name, climb, |path| Self::accepts(&bits, path, rule))
            })
            .collect()
    }

    pub fn projected(
        &mut self,
        rule: &Selector,
        blobs: &[usize],
        climbs: &[usize],
    ) -> Vec<Vec<Vec<Range>>> {
        let (bits, _) = self.plan(&PathContext::from(rule), rule);
        blobs
            .iter()
            .map(|&blob| {
                self.index.syntax[blob]
                    .projected(rule.name, climbs, |path| Self::accepts(&bits, path, rule))
            })
            .collect()
    }

    pub fn delta(&mut self, old: &Selector, new: &Selector) -> (Vec<Delta>, usize) {
        let old_key = PathContext::from(old);
        let new_key = PathContext::from(new);
        let (before, old_work) = self
            .previous
            .take()
            .filter(|(key, _)| *key == old_key)
            .map_or_else(|| self.plan(&old_key, old), |(_, plan)| (plan, 0));
        let (after, new_work) = self.plan(&new_key, new);
        let results = self.index.difference(old, new, |path| {
            (
                Self::accepts(&before, path, old),
                Self::accepts(&after, path, new),
            )
        });
        self.previous = Some((new_key, after));
        (results, old_work + new_work)
    }

    pub fn plan_payload_bytes(&self) -> usize {
        self.previous
            .as_ref()
            .map_or(0, |(_, plan)| plan.capacity() * size_of::<u64>())
    }

    pub fn retained_usage(&self) -> (usize, usize) {
        (self.budget.hits, self.budget.used)
    }
}

fn entries<'a>(file: &'a HashMap<u32, Vec<Posting>>, selector: &Selector) -> &'a [Posting] {
    selector
        .name
        .and_then(|key| file.get(&key))
        .map_or(&[], Vec::as_slice)
}

#[derive(Default)]
struct Reverse {
    parents: Vec<Vec<(u32, u32)>>,
    sites: HashMap<u32, Vec<u32>>,
}

impl Reverse {
    fn update(&mut self, dag: &Dag) {
        let start = self.parents.len();
        self.parents.resize_with(dag.shapes.len(), Vec::new);
        for (id, entry) in dag.shapes.iter().enumerate().skip(start) {
            if let Some(name) = entry.shape.site {
                self.sites.entry(name).or_default().push(id as u32);
            }
            for &(label, child) in &entry.shape.children {
                self.parents[child as usize].push((id as u32, label));
            }
        }
    }
}

struct Frontier {
    members: Vec<u32>,
    through: usize,
    epoch: usize,
    last_epoch: usize,
    initial_edges: usize,
}

#[derive(Default)]
struct Suffixes {
    by_name: HashMap<u32, usize>,
    by_step: HashMap<(usize, Label), usize>,
    frontiers: Vec<Frontier>,
    marks: Vec<usize>,
    generation: usize,
    hits: usize,
    epoch: usize,
    cross_rule_hits: usize,
    avoided_reverse_edges: usize,
    sparse_complement: bool,
}

impl Suffixes {
    fn seed(&mut self, name: u32, reverse: &Reverse) -> usize {
        let sites = reverse.sites.get(&name).map_or(&[][..], Vec::as_slice);
        if let Some(&id) = self.by_name.get(&name) {
            let frontier = &mut self.frontiers[id];
            let start = sites.partition_point(|&site| (site as usize) < frontier.through);
            frontier.members.extend_from_slice(&sites[start..]);
            frontier.through = reverse.parents.len();
            return id;
        }
        let id = self.frontiers.len();
        self.frontiers.push(Frontier {
            members: sites.to_vec(),
            through: reverse.parents.len(),
            epoch: self.epoch,
            last_epoch: self.epoch,
            initial_edges: 0,
        });
        self.by_name.insert(name, id);
        id
    }

    fn extend(
        &mut self,
        tail: usize,
        edge: Label,
        dag: &Dag,
        reverse: &Reverse,
        labels: &[Label],
    ) -> usize {
        if let Some(&id) = self.by_step.get(&(tail, edge)) {
            self.hits += 1;
            if self.frontiers[id].epoch < self.epoch {
                self.cross_rule_hits += 1;
                if self.frontiers[id].last_epoch != self.epoch {
                    self.avoided_reverse_edges += self.frontiers[id].initial_edges;
                    self.frontiers[id].last_epoch = self.epoch;
                }
            }
            let start = self.frontiers[id].through;
            let (earlier, current) = self.frontiers.split_at_mut(id);
            let members = &earlier[tail].members;
            let frontier = &mut current[0];
            for (node, entry) in dag.shapes.iter().enumerate().skip(start) {
                if entry.shape.children.iter().any(|&(label, child)| {
                    edge.matches(labels[label as usize]) && members.binary_search(&child).is_ok()
                }) {
                    frontier.members.push(node as u32);
                }
            }
            frontier.through = dag.shapes.len();
            return id;
        }
        self.generation += 1;
        let mut frontier = Vec::new();
        let mut initial_edges = 0;
        for &child in &self.frontiers[tail].members {
            initial_edges += reverse.parents[child as usize].len();
            for &(parent, actual) in &reverse.parents[child as usize] {
                let mark = &mut self.marks[parent as usize];
                if *mark != self.generation && edge.matches(labels[actual as usize]) {
                    *mark = self.generation;
                    frontier.push(parent);
                }
            }
        }
        frontier.sort_unstable();
        let id = self.frontiers.len();
        self.frontiers.push(Frontier {
            members: frontier,
            through: dag.shapes.len(),
            epoch: self.epoch,
            last_epoch: self.epoch,
            initial_edges,
        });
        self.by_step.insert((tail, edge), id);
        id
    }

    fn plan(
        &mut self,
        selector: &Selector,
        dag: &Dag,
        reverse: &Reverse,
        labels: &[Label],
    ) -> Plan {
        let Some(name) = selector.name else {
            return Plan::default();
        };
        if selector.negated || selector.ancestor.is_some() {
            let mut plan = Plan {
                name: Some(name),
                negated: selector.negated,
                ancestor: selector.ancestor,
                edges: selector.edges.clone(),
                ..Plan::default()
            };
            if self.sparse_complement && selector.ancestor.is_none() {
                plan.build_complement(selector, reverse);
            } else {
                plan.append(dag, labels, selector);
            }
            return plan;
        }
        let tail = self.seed(name, reverse);
        self.positive_plan(selector, tail, dag, reverse, labels)
    }

    fn positive_plan(
        &mut self,
        selector: &Selector,
        mut tail: usize,
        dag: &Dag,
        reverse: &Reverse,
        labels: &[Label],
    ) -> Plan {
        let mut completions = vec![0u64; reverse.parents.len()];
        for (prefix, edge) in selector.edges.iter().enumerate().rev() {
            // A prefix of length prefix+1 has matched before the current node.
            for &id in &self.frontiers[tail].members {
                completions[id as usize] |= 1 << prefix;
            }
            tail = self.extend(tail, *edge, dag, reverse, labels);
        }
        let mut inside = vec![false; reverse.parents.len()];
        let mut pending = Vec::new();
        for &id in &self.frontiers[tail].members {
            inside[id as usize] = true;
            pending.push(id);
        }
        while let Some(node) = pending.pop() {
            for &(parent, _) in &reverse.parents[node as usize] {
                if !inside[parent as usize] {
                    inside[parent as usize] = true;
                    pending.push(parent);
                }
            }
        }
        Plan {
            name: selector.name,
            edges: selector.edges.clone(),
            negated: false,
            ancestor: None,
            completions,
            inside,
            rank: None,
        }
    }
}

#[derive(Default)]
struct Plan {
    name: Option<u32>,
    edges: Vec<Label>,
    negated: bool,
    ancestor: Option<u16>,
    completions: Vec<u64>,
    inside: Vec<bool>,
    rank: Option<Rank>,
}

#[derive(Clone, Hash, PartialEq, Eq)]
struct PlanKey {
    name: Option<u32>,
    edges: Vec<Label>,
    ancestor: Option<u16>,
    negated: bool,
    climb: usize,
}

impl From<&Selector> for PlanKey {
    fn from(rule: &Selector) -> Self {
        Self {
            name: rule.name,
            edges: rule.edges.clone(),
            ancestor: rule.ancestor,
            negated: rule.negated,
            climb: 0,
        }
    }
}

struct Retained<T> {
    plan: Rc<T>,
    bytes: usize,
    last_use: usize,
}

struct Budget<K, T> {
    limit: usize,
    used: usize,
    clock: usize,
    hits: usize,
    plans: HashMap<K, Retained<T>>,
}

impl<K: Eq + std::hash::Hash + Clone, T> Budget<K, T> {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            used: 0,
            clock: 0,
            hits: 0,
            plans: HashMap::new(),
        }
    }

    fn get(&mut self, key: &K) -> Option<Rc<T>> {
        self.clock += 1;
        let entry = self.plans.get_mut(key)?;
        entry.last_use = self.clock;
        self.hits += 1;
        Some(entry.plan.clone())
    }

    fn insert(&mut self, key: K, plan: Rc<T>, bytes: usize) {
        if bytes == 0 || bytes > self.limit {
            return;
        }
        while self.used + bytes > self.limit {
            let (oldest, entry) = self
                .plans
                .iter()
                .min_by_key(|(_, entry)| entry.last_use)
                .unwrap();
            let key = oldest.clone();
            self.used -= entry.bytes;
            self.plans.remove(&key);
        }
        self.used += bytes;
        self.plans.insert(
            key,
            Retained {
                plan,
                bytes,
                last_use: self.clock,
            },
        );
    }
}

struct Rank {
    present: Vec<u64>,
    start: Vec<u32>,
}

impl Rank {
    fn index(&self, shape: usize) -> Option<usize> {
        let block = shape / 64;
        let bit = 1u64 << (shape % 64);
        let present = self.present[block];
        (present & bit != 0)
            .then(|| self.start[block] as usize + (present & (bit - 1)).count_ones() as usize)
    }
}

impl Plan {
    fn compact(&mut self) {
        let dense = self.completions.len();
        let nonzero = self
            .completions
            .iter()
            .zip(&self.inside)
            .filter(|&(&bits, &local)| bits != 0 || local)
            .count();
        let blocks = dense.div_ceil(64);
        if nonzero * (size_of::<u64>() + size_of::<bool>())
            + blocks * (size_of::<u64>() + size_of::<u32>())
            >= self.payload_bytes()
        {
            return;
        }
        let mut present = vec![0u64; blocks];
        let mut start = Vec::with_capacity(blocks);
        let mut completions = Vec::with_capacity(nonzero);
        let mut inside = Vec::with_capacity(nonzero);
        for (id, (&bits, &local)) in self.completions.iter().zip(&self.inside).enumerate() {
            if id % 64 == 0 {
                start.push(completions.len() as u32);
            }
            if bits != 0 || local {
                present[id / 64] |= 1 << (id % 64);
                completions.push(bits);
                inside.push(local);
            }
        }
        self.completions = completions;
        self.inside = inside;
        self.rank = Some(Rank { present, start });
    }

    fn payload_bytes(&self) -> usize {
        self.completions.capacity() * size_of::<u64>()
            + self.inside.capacity() * size_of::<bool>()
            + self.rank.as_ref().map_or(0, |rank| {
                rank.present.capacity() * size_of::<u64>()
                    + rank.start.capacity() * size_of::<u32>()
            })
    }

    fn build_complement(&mut self, rule: &Selector, reverse: &Reverse) {
        self.completions.resize(reverse.parents.len(), 0);
        self.inside.resize(reverse.parents.len(), false);
        let Some(last) = self.edges.len().checked_sub(1) else {
            return;
        };
        let mut pending = BinaryHeap::new();
        if let Some(sites) = rule.name.and_then(|name| reverse.sites.get(&name)) {
            for &site in sites {
                self.completions[site as usize] = 1 << last;
                pending.push(Min(site));
            }
        }
        while let Some(Min(node)) = pending.pop() {
            let relevant = self.completions[node as usize];
            for &(parent, label) in &reverse.parents[node as usize] {
                let parent = parent as usize;
                let mask = rule.mask(label);
                let failure = self.inside[node as usize] || relevant & !mask != 0;
                let must = (relevant & mask) >> 1;
                if !failure && must == 0 {
                    continue;
                }
                if !self.inside[parent] && self.completions[parent] == 0 {
                    pending.push(Min(parent as u32));
                }
                self.inside[parent] |= failure;
                self.completions[parent] |= must;
            }
        }
    }

    fn possible(&self, id: u32, state: u64) -> bool {
        if self.name.is_none() {
            return false;
        }
        let shape = id as usize;
        let id = if let Some(rank) = &self.rank {
            let Some(compact) = rank.index(shape) else {
                return false;
            };
            compact
        } else {
            shape
        };
        if self.ancestor.is_some() {
            return if state == 0 {
                self.inside[id]
            } else {
                !self.negated && self.completions[id] != 0
            };
        }
        let relevant = if self.negated { !state } else { state };
        self.inside[id] || self.completions[id] & relevant != 0
    }

    fn append(&mut self, dag: &Dag, labels: &[Label], rule: &Selector) {
        let Some(name) = self.name else { return };
        if self.ancestor.is_some() {
            for entry in &dag.shapes[self.inside.len()..] {
                let site = entry.shape.site == Some(name);
                let mut any_anchor = site;
                let mut possible = site && self.negated;
                for &(label, child) in &entry.shape.children {
                    let child = child as usize;
                    let present = self.completions[child] != 0;
                    any_anchor |= present;
                    possible |= if rule.mask(label) != 0 {
                        !self.negated && present
                    } else {
                        self.inside[child]
                    };
                }
                self.completions.push(u64::from(any_anchor));
                self.inside.push(possible);
            }
            return;
        }
        if self.negated {
            // An unfulfilled prefix obligation supplies a complement match.
            let anchor = self.edges.len().checked_sub(1).map_or(0, |edge| 1 << edge);
            for entry in &dag.shapes[self.inside.len()..] {
                let mut must = if entry.shape.site == Some(name) {
                    anchor
                } else {
                    0
                };
                let mut failure = false;
                for &(label, child) in &entry.shape.children {
                    let child = child as usize;
                    let child_must = self.completions[child];
                    let compatible = rule.mask(label);
                    failure |= self.inside[child] || child_must & !compatible != 0;
                    must |= (child_must & compatible) >> 1;
                }
                self.completions.push(must);
                self.inside.push(failure);
            }
            return;
        }
        self.append_positive(dag, labels, None);
    }

    fn append_positive(&mut self, dag: &Dag, labels: &[Label], guard: Option<&[u32]>) {
        for (id, entry) in dag.shapes.iter().enumerate().skip(self.inside.len()) {
            let site = if let Some(guard) = guard {
                guard.binary_search(&(id as u32)).is_ok()
            } else {
                entry.shape.site == self.name
            };
            let mut completion = 0;
            let mut inside = site && self.edges.is_empty();
            if site && !self.edges.is_empty() {
                completion = 1 << (self.edges.len() - 1);
            }
            for &(label, child) in &entry.shape.children {
                let child = child as usize;
                let actual = labels[label as usize];
                let mut bits = self.completions[child];
                inside |= self.inside[child];
                while bits != 0 {
                    let edge = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    if self.edges[edge].matches(actual) {
                        if edge == 0 {
                            inside = true;
                        } else {
                            completion |= 1 << (edge - 1);
                        }
                    }
                }
            }
            self.completions.push(completion);
            self.inside.push(inside);
        }
    }
}

#[derive(Default)]
pub struct Factored {
    pub dag: Dag,
    reverse: Reverse,
    suffixes: Suffixes,
    previous: Option<Rc<Plan>>,
    rebuild_suffixes: bool,
    compact: bool,
    budget: Option<Budget<PlanKey, Plan>>,
    live_plans: Option<HashMap<PlanKey, Plan>>,
    branch_plans: HashMap<branches::Pattern, branches::BranchPlan>,
    branch_local: branches::LocalPlans,
    persistent_pair: Option<branches::PersistentPair>,
    active_shapes: Option<Vec<u32>>,
    pub literal_files: LiteralFiles,
}

#[derive(Default)]
pub struct LiteralFiles {
    slots: HashMap<Vec<u8>, u64>,
    files: Vec<(u64, u64)>,
}

impl LiteralFiles {
    pub fn literal_slot(&mut self, literal: &[u8]) -> Option<u64> {
        if let Some(&bit) = self.slots.get(literal) {
            return Some(bit);
        }
        let bit = 1u64.checked_shl(self.slots.len() as u32)?;
        self.slots.insert(literal.to_vec(), bit);
        Some(bit)
    }

    pub fn file_may_contain(
        &mut self,
        blob: usize,
        bit: u64,
        source: &[u8],
        literal: &memchr::memmem::Finder<'_>,
    ) -> bool {
        if self.files.len() <= blob {
            self.files.resize(blob + 1, (0, 0));
        }
        let (tested, present) = &mut self.files[blob];
        if *tested & bit == 0 {
            *tested |= bit;
            if literal.find(source).is_some() {
                *present |= bit;
            }
        }
        *present & bit != 0
    }
}

impl Factored {
    pub(crate) fn enable_persistent_pair(&mut self) {
        self.persistent_pair = Some(branches::PersistentPair::default());
    }

    pub(crate) fn active_view() -> Self {
        Self {
            active_shapes: Some(Vec::new()),
            ..Self::live()
        }
    }

    pub(crate) fn update_active_roots(
        &mut self,
        added: impl Iterator<Item = usize>,
        removed: impl Iterator<Item = usize>,
    ) {
        let Some(counts) = &mut self.active_shapes else {
            return;
        };
        counts.resize(self.dag.shapes.len(), 0);
        let mut pending = Vec::new();
        for (is_addition, blob) in added
            .map(|blob| (true, blob))
            .chain(removed.map(|blob| (false, blob)))
        {
            if let Some((layout, _)) = self.dag.roots[blob] {
                pending.push(self.dag.layouts[layout as usize].shape);
            }
            while let Some(shape) = pending.pop() {
                let refs = &mut counts[shape as usize];
                let crossed_boundary = if is_addition {
                    *refs += 1;
                    *refs == 1
                } else {
                    *refs -= 1;
                    *refs == 0
                };
                if crossed_boundary {
                    pending.extend(
                        self.dag.shapes[shape as usize]
                            .shape
                            .children
                            .iter()
                            .map(|&(_, child)| child),
                    );
                }
            }
        }
    }

    pub fn anchored_guard(
        &mut self,
        rule: &Selector,
        climb: usize,
        labels: &[Label],
        captures: &[u32],
        guard: &mut AnchoredGuards,
    ) -> bool {
        let Some(name) = rule.name else { return false };
        if rule.negated || rule.ancestor.is_some() || rule.edges.len() != climb {
            return false;
        }
        let mut frontier = self.suffixes.seed(name, &self.reverse);
        for &edge in rule.edges.iter().rev() {
            frontier = self
                .suffixes
                .extend(frontier, edge, &self.dag, &self.reverse, labels);
        }
        let root = rule
            .edges
            .first()
            .map_or(name, |edge| u32::from(edge.parent));
        guard.insert(captures, root, &self.suffixes.frontiers[frontier].members)
    }

    pub fn session() -> Self {
        let mut index = Self::budget(8 * 1024 * 1024);
        index.enable_branch_lru(16 * 1024 * 1024);
        index
    }

    pub fn session_index_bytes(&self) -> [usize; 3] {
        let shapes = self.dag.shapes.capacity() * size_of::<Entry>()
            + self.dag.ids.capacity() * (size_of::<Rc<Shape>>() + size_of::<u32>() + 1)
            + self
                .dag
                .shapes
                .iter()
                .map(|entry| {
                    size_of::<Shape>()
                        + 2 * size_of::<usize>()
                        + size_of_val(&*entry.shape.children)
                })
                .sum::<usize>();
        let layouts = self.dag.layouts.capacity() * size_of::<Rc<Layout>>()
            + self.dag.layout_ids.capacity() * (size_of::<Rc<Layout>>() + size_of::<u32>() + 1)
            + self.dag.roots.capacity() * size_of::<Option<(u32, u32)>>()
            + self
                .dag
                .layouts
                .iter()
                .map(|layout| {
                    size_of::<Layout>() + 2 * size_of::<usize>() + size_of_val(&*layout.children)
                })
                .sum::<usize>();
        let reverse = self.reverse.parents.capacity() * size_of::<Vec<(u32, u32)>>()
            + self
                .reverse
                .parents
                .iter()
                .map(|links| links.capacity() * size_of::<(u32, u32)>())
                .sum::<usize>()
            + self
                .reverse
                .sites
                .values()
                .map(|sites| sites.capacity() * size_of::<u32>())
                .sum::<usize>();
        [shapes, layouts, reverse]
    }

    pub fn session_query_bytes(&self) -> [usize; 4] {
        let [branches, local] = self.branch_memory();
        let dense = self.retained_usage().1 + self.plan_payload_bytes();
        let suffixes = self.suffix_usage().1 + self.suffixes.marks.capacity() * size_of::<usize>();
        [dense, branches, local, suffixes]
    }

    pub fn literal_slot(&mut self, literal: &[u8]) -> Option<u64> {
        self.literal_files.literal_slot(literal)
    }

    pub fn file_may_contain(
        &mut self,
        blob: usize,
        bit: u64,
        source: &[u8],
        literal: &memchr::memmem::Finder<'_>,
    ) -> bool {
        self.literal_files
            .file_may_contain(blob, bit, source, literal)
    }

    pub fn live() -> Self {
        Self {
            live_plans: Some(HashMap::new()),
            ..Self::default()
        }
    }

    pub fn retain<'a>(&mut self, rules: impl Iterator<Item = (&'a Selector, usize)>) {
        if let Some(plans) = &mut self.live_plans {
            let keys: HashSet<_> = rules
                .map(|(rule, climb)| PlanKey {
                    climb,
                    ..PlanKey::from(rule)
                })
                .collect();
            plans.retain(|key, _| keys.contains(key));
        }
    }

    pub fn budget(limit: usize) -> Self {
        Self {
            budget: Some(Budget::new(limit)),
            ..Self::compact()
        }
    }

    pub fn compact() -> Self {
        Self {
            compact: true,
            ..Self::sparse_complement()
        }
    }

    pub fn sparse_complement() -> Self {
        Self {
            suffixes: Suffixes {
                sparse_complement: true,
                ..Suffixes::default()
            },
            ..Self::default()
        }
    }

    pub fn rebuild() -> Self {
        Self {
            rebuild_suffixes: true,
            ..Self::default()
        }
    }

    pub fn finish(&mut self) {
        self.reverse.update(&self.dag);
        self.suffixes.marks.resize(self.dag.shapes.len(), 0);
    }

    pub fn delta(
        &mut self,
        old: &Selector,
        new: &Selector,
        labels: &[Label],
    ) -> (Vec<Delta>, usize) {
        if self.rebuild_suffixes {
            self.suffixes.by_step.clear();
            self.suffixes.by_name.clear();
            self.suffixes.frontiers.clear();
        }
        let previous = self
            .previous
            .take()
            .filter(|plan| {
                plan.name == old.name
                    && plan.edges == old.edges
                    && plan.negated == old.negated
                    && plan.ancestor == old.ancestor
            })
            .unwrap_or_else(|| self.make_plan(old, labels));
        let next = self.make_plan(new, labels);
        let evaluator = FactoredDifference {
            dag: &self.dag,
            old,
            new,
            previous: &previous,
            next: &next,
        };
        let results = self
            .dag
            .roots
            .iter()
            .map(|root| {
                let mut result = (Vec::new(), Vec::new());
                if let Some((layout, start)) = root {
                    evaluator.collect(*layout, *start, (0, 0), &mut result);
                }
                result.0.sort_unstable();
                result.0.dedup();
                result.1.sort_unstable();
                result.1.dedup();
                result
            })
            .collect();
        self.previous = Some(next);
        (results, self.suffixes.frontiers.len())
    }

    fn make_plan(&mut self, selector: &Selector, labels: &[Label]) -> Rc<Plan> {
        let key = self.budget.as_ref().map(|_| PlanKey::from(selector));
        if let (Some(budget), Some(key)) = (&mut self.budget, &key) {
            if let Some(plan) = budget.get(key) {
                return plan;
            }
        }
        let mut plan = self
            .suffixes
            .plan(selector, &self.dag, &self.reverse, labels);
        if self.compact {
            plan.compact();
        }
        let plan = Rc::new(plan);
        if let (Some(budget), Some(key)) = (&mut self.budget, key) {
            budget.insert(key, plan.clone(), plan.payload_bytes());
        }
        plan
    }

    pub fn positions(
        &mut self,
        rule: &Selector,
        labels: &[Label],
        blobs: &[usize],
        climb: usize,
    ) -> Vec<Vec<Range>> {
        self.with_leaf_plan(rule, labels, |dag, plan| {
            Self::enumerate(dag, rule, labels, blobs, plan, climb)
        })
    }

    fn with_leaf_plan<T>(
        &mut self,
        rule: &Selector,
        labels: &[Label],
        use_plan: impl FnOnce(&Dag, &Plan) -> T,
    ) -> T {
        if let Some(plans) = &mut self.live_plans {
            let next = plans
                .entry(PlanKey::from(rule))
                .or_insert_with(|| self.suffixes.plan(rule, &self.dag, &self.reverse, labels));
            next.append(&self.dag, labels, rule);
            return use_plan(&self.dag, next);
        }
        let next = self.make_plan(rule, labels);
        use_plan(&self.dag, &next)
    }

    pub fn projected(
        &mut self,
        rule: &Selector,
        labels: &[Label],
        blobs: &[usize],
        climbs: &[usize],
    ) -> Vec<Vec<Vec<Range>>> {
        self.with_leaf_plan(rule, labels, |dag, summary| {
            let empty = Selector::empty(labels.len());
            let unused = Plan::default();
            let evaluator = FactoredDifference {
                dag,
                old: &empty,
                new: rule,
                previous: &unused,
                next: summary,
            };
            let mut ancestors = Vec::new();
            blobs
                .iter()
                .map(|&blob| {
                    let mut ranges = vec![Vec::new(); climbs.len()];
                    if let Some((layout, start)) = dag.roots[blob] {
                        evaluator.collect_projected(
                            layout,
                            start,
                            0,
                            climbs,
                            &mut ancestors,
                            &mut ranges,
                        );
                    }
                    ranges
                })
                .collect()
        })
    }

    pub fn guarded_positions(
        &mut self,
        whole: &Selector,
        labels: &[Label],
        blobs: &[usize],
        climb: usize,
    ) -> Vec<Vec<Range>> {
        let split = whole.edges.len() - climb;
        let prefix = Selector::adjacent(
            whole.edges[split].parent,
            whole.edges[..split].to_vec(),
            labels,
        );
        let mut frontier = self.suffixes.seed(whole.name.unwrap(), &self.reverse);
        for &edge in whole.edges[split..].iter().rev() {
            frontier = self
                .suffixes
                .extend(frontier, edge, &self.dag, &self.reverse, labels);
        }
        let key = PlanKey {
            climb,
            ..PlanKey::from(whole)
        };
        let plan;
        let summary: &Plan = if let Some(plans) = &mut self.live_plans {
            let next = plans.entry(key).or_insert_with(|| {
                self.suffixes
                    .positive_plan(&prefix, frontier, &self.dag, &self.reverse, labels)
            });
            next.append_positive(
                &self.dag,
                labels,
                Some(&self.suffixes.frontiers[frontier].members),
            );
            next
        } else {
            let cached = self.budget.as_mut().and_then(|budget| budget.get(&key));
            plan = if let Some(cached) = cached {
                cached
            } else {
                let mut next = self.suffixes.positive_plan(
                    &prefix,
                    frontier,
                    &self.dag,
                    &self.reverse,
                    labels,
                );
                if self.compact {
                    next.compact();
                }
                let next = Rc::new(next);
                if let Some(budget) = &mut self.budget {
                    budget.insert(key, next.clone(), next.payload_bytes());
                }
                next
            };
            &plan
        };
        let evaluator = GuardedMatches {
            dag: &self.dag,
            prefix: &prefix,
            summary,
            eligible: &self.suffixes.frontiers[frontier].members,
        };
        blobs
            .iter()
            .map(|&blob| {
                let mut ranges = Vec::new();
                if let Some((layout, start)) = self.dag.roots[blob] {
                    evaluator.collect(layout, start, 0, &mut ranges);
                }
                ranges
            })
            .collect()
    }

    fn enumerate(
        dag: &Dag,
        rule: &Selector,
        labels: &[Label],
        blobs: &[usize],
        next: &Plan,
        climb: usize,
    ) -> Vec<Vec<Range>> {
        let previous = Plan::default();
        let old = Selector::empty(labels.len());
        let evaluator = FactoredDifference {
            dag,
            old: &old,
            new: rule,
            previous: &previous,
            next,
        };
        blobs
            .iter()
            .map(|&blob| {
                let mut diff = (Vec::new(), Vec::new());
                if let Some((layout, offset)) = dag.roots[blob] {
                    if climb == 0 {
                        evaluator.collect(layout, offset, (0, 0), &mut diff);
                    } else {
                        evaluator.collect_projected(
                            layout,
                            offset,
                            0,
                            &[climb],
                            &mut Vec::new(),
                            std::slice::from_mut(&mut diff.1),
                        );
                    }
                }
                diff.1
            })
            .collect()
    }

    pub fn suffix_usage(&self) -> (usize, usize) {
        (
            self.suffixes.hits,
            self.suffixes
                .frontiers
                .iter()
                .map(|frontier| frontier.members.capacity() * size_of::<u32>())
                .sum(),
        )
    }

    pub fn query_memo_entries(&self) -> usize {
        self.suffixes.frontiers.len() + self.branch_memo_entries()
    }

    pub fn begin_rule_epoch(&mut self, epoch: usize) {
        self.suffixes.epoch = epoch;
        self.suffixes.cross_rule_hits = 0;
        self.suffixes.avoided_reverse_edges = 0;
        self.begin_branch_epoch(epoch);
    }

    pub fn discard_query_memos(&mut self) {
        if let Some(pair) = &mut self.persistent_pair {
            *pair = branches::PersistentPair::default();
        }
        self.suffixes = Suffixes {
            sparse_complement: self.suffixes.sparse_complement,
            ..Suffixes::default()
        };
        self.suffixes.marks.resize(self.dag.shapes.len(), 0);
        self.previous = None;
        if let Some(budget) = &mut self.budget {
            *budget = Budget::new(budget.limit);
        }
        self.clear_branch_cache();
    }

    pub fn cross_rule_usage(&self) -> (usize, usize, usize, usize, usize) {
        let (local_hits, shape_evaluations, avoided_shapes) = self.branch_epoch_usage();
        (
            self.suffixes.cross_rule_hits,
            local_hits,
            self.suffixes.avoided_reverse_edges,
            shape_evaluations,
            avoided_shapes,
        )
    }

    pub fn plan_payload_bytes(&self) -> usize {
        self.previous.as_deref().map_or(0, Plan::payload_bytes)
    }

    pub fn retained_usage(&self) -> (usize, usize) {
        self.budget
            .as_ref()
            .map_or((0, 0), |budget| (budget.hits, budget.used))
    }

    pub fn replay(
        &mut self,
        old: &Selector,
        new: &Selector,
        labels: &[Label],
        pairs: &[(usize, Option<usize>, Option<usize>)],
        incremental: bool,
    ) -> Vec<(usize, Delta)> {
        let same = old.same_rule(new);
        let mut previous = self
            .previous
            .take()
            .map(|plan| Rc::try_unwrap(plan).ok().unwrap())
            .unwrap_or_default();
        let mut next = if incremental && same {
            std::mem::take(&mut previous)
        } else {
            self.suffixes.plan(new, &self.dag, &self.reverse, labels)
        };
        if same && incremental {
            next.append(&self.dag, labels, new);
        }
        let results = pairs
            .iter()
            .map(|&(file, before, after)| {
                let root =
                    |blob: usize| self.dag.roots[blob].map(|(id, offset)| (id, offset, 0u64));
                let before = before.and_then(root);
                let after = after.and_then(root);
                let change = if same && before == after {
                    (Vec::new(), Vec::new())
                } else {
                    let previous = if same { &next } else { &previous };
                    let difference = FactoredDifference {
                        dag: &self.dag,
                        old,
                        new,
                        previous,
                        next: &next,
                    };
                    difference.replay(before, after, same)
                };
                (file, change)
            })
            .collect();
        self.previous = Some(Rc::new(next));
        results
    }
}

struct GuardedMatches<'a> {
    dag: &'a Dag,
    prefix: &'a Selector,
    summary: &'a Plan,
    eligible: &'a [u32],
}

impl GuardedMatches<'_> {
    fn collect(&self, id: u32, offset: u32, state: u64, ranges: &mut Vec<Range>) {
        let layout = &self.dag.layouts[id as usize];
        if !self.summary.possible(layout.shape, state) {
            return;
        }
        let shape = &self.dag.shapes[layout.shape as usize].shape;
        if selected(self.prefix, shape.site, state)
            && self.eligible.binary_search(&layout.shape).is_ok()
        {
            ranges.push(layout_range(offset, layout.width));
        }
        for (&(edge, _), &(relative, child)) in shape.children.iter().zip(&layout.children) {
            self.collect(
                child,
                layout_start(offset, relative),
                self.prefix.step(state, edge),
                ranges,
            );
        }
    }
}

struct FactoredDifference<'a> {
    dag: &'a Dag,
    old: &'a Selector,
    new: &'a Selector,
    previous: &'a Plan,
    next: &'a Plan,
}

type Visit = (u32, u32, u64);

impl FactoredDifference<'_> {
    fn collect_projected(
        &self,
        id: u32,
        offset: u32,
        state: u64,
        climbs: &[usize],
        ancestors: &mut Vec<Range>,
        ranges: &mut [Vec<Range>],
    ) {
        let layout = &self.dag.layouts[id as usize];
        if !self.next.possible(layout.shape, state) {
            return;
        }
        let shape = &self.dag.shapes[layout.shape as usize].shape;
        ancestors.push(layout_range(offset, layout.width));
        if selected(self.new, shape.site, state) {
            for (&climb, result) in climbs.iter().zip(ranges.iter_mut()) {
                result.push(ancestors[ancestors.len() - 1 - climb]);
            }
        }
        for (&(edge, _), &(relative, child)) in shape.children.iter().zip(&layout.children) {
            self.collect_projected(
                child,
                layout_start(offset, relative),
                self.new.step(state, edge),
                climbs,
                ancestors,
                ranges,
            );
        }
        ancestors.pop();
    }

    fn replay(&self, before: Option<Visit>, after: Option<Visit>, same: bool) -> Delta {
        let mut result = (Vec::new(), Vec::new());
        if let (Some(before), Some(after)) = (before, after) {
            if before == after {
                self.collect(before.0, before.1, (before.2, after.2), &mut result);
                return sorted_ranges(result);
            }
        }
        self.pair(before, after, same, &mut result);
        let (before, after) = sorted_ranges(result);
        range_change(&before, &after)
    }

    fn pair(&self, before: Option<Visit>, after: Option<Visit>, same: bool, result: &mut Delta) {
        if same && before == after {
            return;
        }
        let before = self.inspect(before, self.previous, self.old, &mut result.0);
        let after = self.inspect(after, self.next, self.new, &mut result.1);
        let old_children = before
            .as_ref()
            .map_or(0, |(layout, _, _)| layout.children.len());
        let new_children = after
            .as_ref()
            .map_or(0, |(layout, _, _)| layout.children.len());
        let descend = |node: Option<(&Layout, u32, u64)>, index: usize, selector: &Selector| {
            let (layout, offset, state) = node?;
            let &(relative, child) = layout.children.get(index)?;
            let shape = &self.dag.shapes[layout.shape as usize].shape;
            Some((
                child,
                offset + relative,
                selector.step(state, shape.children[index].0),
            ))
        };
        for index in 0..old_children.max(new_children) {
            self.pair(
                descend(before, index, self.old),
                descend(after, index, self.new),
                same,
                result,
            );
        }
    }

    fn inspect(
        &self,
        node: Option<Visit>,
        plan: &Plan,
        rule: &Selector,
        ranges: &mut Vec<Range>,
    ) -> Option<(&Layout, u32, u64)> {
        let (id, offset, state) = node?;
        let layout = &self.dag.layouts[id as usize];
        if !plan.possible(layout.shape, state) {
            return None;
        }
        if selected(
            rule,
            self.dag.shapes[layout.shape as usize].shape.site,
            state,
        ) {
            ranges.push((offset, offset + layout.width));
        }
        Some((layout, offset, state))
    }

    fn collect(&self, id: u32, offset: u32, state: (u64, u64), delta: &mut Delta) {
        let layout = &self.dag.layouts[id as usize];
        if !self.previous.possible(layout.shape, state.0)
            && !self.next.possible(layout.shape, state.1)
        {
            return;
        }
        let shape = &self.dag.shapes[layout.shape as usize].shape;
        let change = sign(
            selected(self.old, shape.site, state.0),
            selected(self.new, shape.site, state.1),
        );
        match change {
            1 => delta.0.push(layout_range(offset, layout.width)),
            2 => delta.1.push(layout_range(offset, layout.width)),
            _ => {}
        }
        for (&(edge, _), &(relative, child)) in shape.children.iter().zip(&layout.children) {
            let next = (self.old.step(state.0, edge), self.new.step(state.1, edge));
            self.collect(child, layout_start(offset, relative), next, delta);
        }
    }
}

fn sorted_ranges(mut delta: Delta) -> Delta {
    delta.0.sort_unstable();
    delta.0.dedup();
    delta.1.sort_unstable();
    delta.1.dedup();
    delta
}
