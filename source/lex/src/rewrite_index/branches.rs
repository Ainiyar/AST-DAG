//! Ordered child constraints. The shape plan contains no source positions.

use std::{
    cmp::Ordering,
    collections::{HashMap, HashSet},
    mem::size_of,
    ops::Range as SlotRange,
    rc::Rc,
};

use tree_sitter::Language;

use super::position_work::{layout_range, layout_start};
use super::{Dag, Factored, Label, LayoutScope, OccurrenceFile, Paths, Range, Reverse, token_bit};

#[path = "branch_pair.rs"]
mod branch_pair;
pub(crate) use branch_pair::{PersistentPair, ProjectedBranch};

#[derive(Clone, PartialEq, Eq, Hash)]
enum Kind {
    Exact(u16),
    Named(Vec<u16>),
}

impl Kind {
    fn accepts(&self, kind: u16) -> bool {
        match self {
            Self::Exact(id) => *id == kind,
            Self::Named(ids) => ids.binary_search(&kind).is_ok(),
        }
    }

    fn mask(&self) -> u128 {
        match self {
            Self::Exact(id) => token_bit(u32::from(*id)),
            Self::Named(ids) => ids
                .iter()
                .fold(0, |bits, &id| bits | token_bit(u32::from(id))),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Atom {
    kind: Kind,
    field: Option<u16>,
    children: Vec<usize>,
    absent: Vec<u16>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Pattern(Vec<Atom>);

impl Pattern {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn compile(source: &str, language: &Language) -> Self {
        fn read<'a>(
            words: &mut impl Iterator<Item = &'a str>,
            atoms: &mut Vec<Atom>,
            language: &Language,
        ) -> usize {
            let mode = words.next().unwrap();
            let name = words.next().unwrap();
            let field = words
                .next()
                .filter(|name| !name.is_empty())
                .map(|name| language.field_id_for_name(name).unwrap().get());
            let descriptor = words.next().unwrap();
            let (arity, absent) = descriptor.split_once(':').unwrap_or((descriptor, ""));
            let arity: usize = arity.parse().unwrap();
            let absent = absent
                .split(',')
                .filter(|name| !name.is_empty())
                .map(|name| language.field_id_for_name(name).unwrap().get())
                .collect();
            let kind = if mode == "named" && name == "_" {
                Kind::Named(
                    (0..language.node_kind_count() as u16)
                        .filter(|&id| language.node_kind_is_named(id))
                        .collect(),
                )
            } else if mode == "kinds" {
                let mut kinds: Vec<_> = name
                    .split(',')
                    .map(|name| language.id_for_node_kind(name, true))
                    .collect();
                kinds.sort_unstable();
                Kind::Named(kinds)
            } else {
                Kind::Exact(language.id_for_node_kind(name, mode == "named"))
            };
            let index = atoms.len();
            atoms.push(Atom {
                kind,
                field,
                children: Vec::new(),
                absent,
            });
            let children = (0..arity).map(|_| read(words, atoms, language)).collect();
            atoms[index].children = children;
            index
        }
        let mut atoms = Vec::new();
        read(&mut source.split('\t'), &mut atoms, language);
        Self(atoms)
    }

    fn child_matches(&self, slot: usize, label: Label) -> bool {
        let atom = &self.0[slot];
        atom.field.is_none_or(|field| field == label.field) && atom.kind.accepts(label.child)
    }
}

// Each slot's children must be chosen in increasing order. A child can
// participate exactly when it leaves room for the earliest feasible prefix
// and the latest feasible suffix. No complete binding tuple is needed.
fn bounds(
    slots: &[usize],
    children: usize,
    mut accepts: impl FnMut(usize, usize) -> bool,
) -> Option<Vec<SlotRange<usize>>> {
    if slots.len() > children {
        return None;
    }
    let mut spans = Vec::with_capacity(slots.len());
    let mut start = 0;
    for &slot in slots {
        spans.push(start..children);
        start = (start..children).find(|&child| accepts(slot, child))? + 1;
    }
    let mut end = children;
    for (&slot, span) in slots.iter().zip(&mut spans).rev() {
        span.end = end;
        end = (span.start..end)
            .rev()
            .find(|&child| accepts(slot, child))?;
    }
    Some(spans)
}

type SlotMatches = Rc<[(usize, usize)]>;
type LocalKey = (u32, u32);

#[derive(PartialEq, Eq, Hash)]
struct LocalPattern {
    kind: Kind,
    children: Vec<(Option<u16>, u32)>,
    absent: Vec<u16>,
}

struct LocalMemoEntry {
    slots: Option<SlotMatches>,
    epoch: usize,
    last_epoch: usize,
    newer: Option<LocalKey>,
    older: Option<LocalKey>,
}

struct LocalLru {
    limit: usize,
    newest: Option<LocalKey>,
    oldest: Option<LocalKey>,
}

#[derive(Default)]
pub(super) struct LocalPlans {
    ids: HashMap<Rc<LocalPattern>, u32>,
    patterns: Vec<Rc<LocalPattern>>,
    entries: HashMap<LocalKey, LocalMemoEntry>,
    limit: Option<(usize, bool)>,
    lru: Option<LocalLru>,
    bytes: usize,
    peak_scratch_bytes: usize,
    hits: usize,
    active: HashSet<u32>,
    epoch: usize,
    cross_rule_hits: usize,
    shape_evaluations: usize,
    avoided_shapes: usize,
}

impl LocalPlans {
    fn unlink(&mut self, key: LocalKey) {
        let entry = &self.entries[&key];
        let (older, newer) = (entry.older, entry.newer);
        let order = self.lru.as_mut().unwrap();
        if let Some(older) = older {
            self.entries.get_mut(&older).unwrap().newer = newer;
        } else {
            order.oldest = newer;
        }
        if let Some(newer) = newer {
            self.entries.get_mut(&newer).unwrap().older = older;
        } else {
            order.newest = older;
        }
    }

    fn link_newest(&mut self, key: LocalKey) {
        let order = self.lru.as_mut().unwrap();
        let entry = self.entries.get_mut(&key).unwrap();
        entry.older = order.newest;
        entry.newer = None;
        if let Some(newest) = order.newest {
            self.entries.get_mut(&newest).unwrap().newer = Some(key);
        } else {
            order.oldest = Some(key);
        }
        order.newest = Some(key);
    }

    fn remember(&mut self, key: LocalKey, slots: Option<SlotMatches>) {
        let answer = LocalMemoEntry {
            slots,
            epoch: self.epoch,
            last_epoch: self.epoch,
            newer: None,
            older: None,
        };
        let bytes = Self::entry_bytes(&answer);
        if let Some(order) = &self.lru {
            let limit = order.limit;
            if bytes > limit {
                return;
            }
            while self.bytes + bytes > limit {
                let oldest = self.lru.as_ref().unwrap().oldest.unwrap();
                self.unlink(oldest);
                self.bytes -= Self::entry_bytes(&self.entries.remove(&oldest).unwrap());
            }
        }
        self.bytes += bytes;
        self.entries.insert(key, answer);
        if self.lru.is_some() {
            self.link_newest(key);
        }
    }

    fn compile(&mut self, pattern: &Pattern) -> Vec<u32> {
        let mut ids = vec![0; pattern.0.len()];
        for (index, atom) in pattern.0.iter().enumerate().rev() {
            let key = LocalPattern {
                kind: atom.kind.clone(),
                absent: atom.absent.clone(),
                children: atom
                    .children
                    .iter()
                    .map(|&child| (pattern.0[child].field, ids[child]))
                    .collect(),
            };
            ids[index] = if let Some(&id) = self.ids.get(&key) {
                id
            } else {
                let id = self.patterns.len() as u32;
                let key = Rc::new(key);
                self.ids.insert(key.clone(), id);
                self.patterns.push(key);
                id
            };
        }
        ids
    }

    fn matches(&mut self, dag: &Dag, labels: &[Label], query: u32, id: u32) -> Option<SlotMatches> {
        let key = (query, id);
        if let Some(answer) = self.entries.get_mut(&key) {
            self.hits += 1;
            if answer.epoch < self.epoch {
                self.cross_rule_hits += 1;
                if answer.last_epoch != self.epoch {
                    self.avoided_shapes += 1;
                    answer.last_epoch = self.epoch;
                }
            }
            let answer = answer.slots.clone();
            if self
                .lru
                .as_ref()
                .is_some_and(|order| order.newest != Some(key))
            {
                self.unlink(key);
                self.link_newest(key);
            }
            return answer;
        }
        self.shape_evaluations += 1;
        let pattern = self.patterns[query as usize].clone();
        let children = &dag.shapes[id as usize].shape.children;
        if children
            .iter()
            .any(|&(label, _)| pattern.absent.contains(&labels[label as usize].field))
        {
            self.remember(key, None);
            return None;
        }
        let slots: Vec<_> = (0..pattern.children.len()).collect();
        let mut accepts = |slot: usize, index: usize| {
            let (edge, child) = children[index];
            let label = labels[edge as usize];
            let (field, child_query) = pattern.children[slot];
            let subpattern = &self.patterns[child_query as usize];
            field.is_none_or(|field| field == label.field)
                && subpattern.kind.accepts(label.child)
                && (subpattern.children.is_empty() && subpattern.absent.is_empty()
                    || self.matches(dag, labels, child_query, child).is_some())
        };
        let qualified = bounds(&slots, children.len(), &mut accepts).map(|spans| {
            let mut matched = Vec::new();
            for (slot, span) in spans.into_iter().enumerate() {
                matched.extend(
                    span.filter(|&child| accepts(slot, child))
                        .map(|child| (slot, child)),
                );
            }
            SlotMatches::from(matched)
        });
        self.remember(key, qualified.clone());
        qualified
    }

    fn entry_bytes(plan: &LocalMemoEntry) -> usize {
        size_of::<(LocalKey, LocalMemoEntry)>()
            + plan
                .slots
                .as_ref()
                .map_or(0, |slots| std::mem::size_of_val(slots.as_ref()))
    }

    fn trim(&mut self, dag: &Dag, reverse: &Reverse) {
        self.peak_scratch_bytes = self.peak_scratch_bytes.max(self.bytes);
        let Some((limit, shared)) = self.limit else {
            return;
        };
        if self.bytes <= limit {
            return;
        }
        let value = |shape: u32| {
            (1 + reverse.parents[shape as usize].len())
                * (1 + dag.shapes[shape as usize].shape.children.len())
        };
        let mut ranked: Vec<_> = self.entries.drain().collect();
        ranked.sort_unstable_by(|(left, left_plan), (right, right_plan)| {
            let score = if shared {
                (value(right.1) * Self::entry_bytes(left_plan))
                    .cmp(&(value(left.1) * Self::entry_bytes(right_plan)))
            } else {
                Ordering::Equal
            };
            score.then_with(|| left.cmp(right))
        });
        self.bytes = 0;
        for (key, plan) in ranked {
            let size = Self::entry_bytes(&plan);
            if self.bytes + size <= limit {
                self.bytes += size;
                self.entries.insert(key, plan);
            }
        }
        self.entries.shrink_to_fit();
    }

    fn retain_active(&mut self, ids: HashSet<u32>) {
        if self.lru.is_some() {
            return;
        }
        if self.active != ids {
            self.active = ids;
            self.entries
                .retain(|(query, _), _| self.active.contains(query));
            self.bytes = self.entries.values().map(Self::entry_bytes).sum();
        }
    }
}

#[derive(Default)]
struct ShapeBitmap {
    blocks: Vec<u64>,
    populated: usize,
}

impl ShapeBitmap {
    fn push(&mut self, value: bool) {
        let mask = 1u64 << (self.populated % 64);
        if mask == 1 {
            self.blocks.push(0);
        }
        if value {
            *self.blocks.last_mut().unwrap() |= mask;
        }
        self.populated += 1;
    }

    fn contains(&self, id: usize) -> bool {
        self.blocks[id / 64] & (1 << (id % 64)) != 0
    }
}

#[derive(Default)]
pub(super) struct BranchPlan {
    reachable: ShapeBitmap,
    here: ShapeBitmap,
}

impl BranchPlan {
    fn extend(&mut self, query: &mut LayoutQuery<'_>) {
        let dag = query.dag;
        for id in self.reachable.populated..dag.shapes.len() {
            let shape = &dag.shapes[id].shape;
            let here = shape
                .site
                .is_some_and(|kind| query.pattern.0[0].kind.accepts(kind as u16))
                && query
                    .local
                    .matches(dag, query.labels, query.ids[0], id as u32)
                    .is_some();
            self.here.push(here);
            self.reachable.push(
                here || shape
                    .children
                    .iter()
                    .any(|&(_, child)| self.reachable.contains(child as usize)),
            );
        }
    }

    fn enumerate(
        &self,
        query: &mut LayoutQuery<'_>,
        id: u32,
        offset: u32,
        out: &mut Vec<(u32, u32, u32)>,
    ) {
        let layout = &query.dag.layouts[id as usize];
        if !self.reachable.contains(layout.shape as usize) {
            return;
        }
        if self.here.contains(layout.shape as usize) {
            query.emit(id, offset, 0, out);
        }
        for &(relative, child) in &layout.children {
            self.enumerate(query, child, layout_start(offset, relative), out);
        }
    }
}

struct LayoutQuery<'a> {
    dag: &'a Dag,
    labels: &'a [Label],
    pattern: &'a Pattern,
    ids: &'a [u32],
    captures: &'a [Vec<u32>],
    local: &'a mut LocalPlans,
}

impl LayoutQuery<'_> {
    fn enumerate_scoped(
        &mut self,
        id: u32,
        offset: u32,
        scope: &LayoutScope,
        mask: u128,
        out: &mut Vec<(u32, u32, u32)>,
    ) {
        let layout = &self.dag.layouts[id as usize];
        let entry = &self.dag.shapes[layout.shape as usize];
        if entry.candidates & mask == 0 || !scope.intersects(layout_range(offset, layout.width)) {
            return;
        }
        if entry
            .shape
            .site
            .is_some_and(|id| self.pattern.0[0].kind.accepts(id as u16))
            && self
                .local
                .matches(self.dag, self.labels, self.ids[0], layout.shape)
                .is_some()
        {
            self.emit(id, offset, 0, out);
        }
        for &(relative, child) in &layout.children {
            self.enumerate_scoped(child, layout_start(offset, relative), scope, mask, out);
        }
    }

    fn emit(&mut self, id: u32, offset: u32, slot: usize, out: &mut Vec<(u32, u32, u32)>) {
        let layout = &self.dag.layouts[id as usize];
        if !self.captures[slot].is_empty() {
            let (start, end) = layout_range(offset, layout.width);
            out.extend(
                self.captures[slot]
                    .iter()
                    .map(|&capture| (capture, start, end)),
            );
        }
        let children = &self.pattern.0[slot].children;
        if children.is_empty() {
            return;
        }
        let matched = self
            .local
            .matches(self.dag, self.labels, self.ids[slot], layout.shape)
            .unwrap();
        for &(child_slot, index) in matched.iter() {
            let (relative, child) = layout.children[index];
            self.emit(
                child,
                layout_start(offset, relative),
                children[child_slot],
                out,
            );
        }
    }
}

impl Factored {
    pub fn scoped_branch_positions(
        &mut self,
        pattern: &Pattern,
        labels: &[Label],
        blobs: &[usize],
        scopes: &[LayoutScope],
        captures: &[Vec<u32>],
        out: &mut [Vec<(u32, u32, u32)>],
    ) {
        let ids = self.branch_local.compile(pattern);
        let mut query = LayoutQuery {
            dag: &self.dag,
            labels,
            pattern,
            ids: &ids,
            captures,
            local: &mut self.branch_local,
        };
        let mask = pattern.0[0].kind.mask();
        let mut scratch = Vec::new();
        for ((&blob, scope), result) in blobs.iter().zip(scopes).zip(out) {
            if !scope.is_empty()
                && let Some((layout, offset)) = self.dag.roots[blob]
            {
                query.enumerate_scoped(layout, offset, scope, mask, &mut scratch);
                result.extend(
                    scratch
                        .drain(..)
                        .filter(|&(_, lo, hi)| scope.includes_capture((lo, hi))),
                );
            }
        }
        self.branch_local.trim(&self.dag, &self.reverse);
    }

    pub fn branch_positions(
        &mut self,
        pattern: &Pattern,
        labels: &[Label],
        blobs: &[usize],
        captures: &[Vec<u32>],
        out: &mut [Vec<(u32, u32, u32)>],
    ) {
        if !self.branch_plans.contains_key(pattern) {
            self.branch_plans
                .insert(pattern.clone(), BranchPlan::default());
        }
        let plan = self.branch_plans.get_mut(pattern).unwrap();
        let ids = self.branch_local.compile(pattern);
        let mut query = LayoutQuery {
            dag: &self.dag,
            labels,
            pattern,
            ids: &ids,
            captures,
            local: &mut self.branch_local,
        };
        plan.extend(&mut query);
        for (&blob, result) in blobs.iter().zip(out) {
            if let Some((layout, offset)) = self.dag.roots[blob] {
                plan.enumerate(&mut query, layout, offset, result);
            }
        }
        self.branch_local.trim(&self.dag, &self.reverse);
    }

    pub fn set_branch_limit(&mut self, bytes: usize, shared: bool) {
        self.branch_local.limit = Some((bytes, shared));
    }

    pub fn enable_branch_lru(&mut self, limit: usize) {
        self.branch_local.lru = Some(LocalLru {
            limit,
            newest: None,
            oldest: None,
        });
    }

    pub(super) fn clear_branch_cache(&mut self) {
        let limit = self.branch_local.lru.as_ref().map(|lru| lru.limit);
        self.branch_plans.clear();
        self.branch_local = LocalPlans::default();
        if let Some(limit) = limit {
            self.enable_branch_lru(limit);
        }
    }

    pub(super) fn branch_memory(&self) -> [usize; 2] {
        let plans = self
            .branch_plans
            .values()
            .map(|plan| {
                (plan.reachable.blocks.capacity() + plan.here.blocks.capacity()) * size_of::<u64>()
            })
            .sum();
        let vacancies = self.branch_local.entries.capacity() - self.branch_local.entries.len();
        let local = self.branch_local.bytes
            + vacancies * size_of::<(LocalKey, LocalMemoEntry)>()
            + self.branch_local.entries.capacity();
        [plans, local]
    }

    pub fn branch_usage(&self) -> (usize, usize, usize) {
        (
            self.branch_local.bytes,
            self.branch_local.peak_scratch_bytes,
            self.branch_local.hits,
        )
    }

    pub(super) fn branch_memo_entries(&self) -> usize {
        self.branch_local.entries.len()
    }

    pub(super) fn begin_branch_epoch(&mut self, epoch: usize) {
        self.branch_local.epoch = epoch;
        self.branch_local.cross_rule_hits = 0;
        self.branch_local.shape_evaluations = 0;
        self.branch_local.avoided_shapes = 0;
    }

    pub(super) fn branch_epoch_usage(&self) -> (usize, usize, usize) {
        (
            self.branch_local.cross_rule_hits,
            self.branch_local.shape_evaluations,
            self.branch_local.avoided_shapes,
        )
    }

    pub fn retain_branches<'a>(&mut self, patterns: impl Iterator<Item = &'a Pattern>) {
        let patterns: Vec<_> = patterns.collect();
        self.branch_plans.retain(|key, _| patterns.contains(&key));
        let ids = patterns
            .into_iter()
            .flat_map(|pattern| self.branch_local.compile(pattern))
            .collect();
        self.branch_local.retain_active(ids);
    }
}

struct PositionMatch {
    range: Range,
    children: Vec<(usize, PositionMatch)>,
}

impl PositionMatch {
    fn emit(
        &self,
        slot: usize,
        captures: &[Vec<u32>],
        scope: Option<&LayoutScope>,
        out: &mut Vec<(u32, u32, u32)>,
    ) {
        let (start, end) = self.range;
        if scope.is_none_or(|scope| scope.contains(self.range)) {
            out.extend(captures[slot].iter().map(|&capture| (capture, start, end)));
        }
        for (slot, child) in &self.children {
            child.emit(*slot, captures, scope, out);
        }
    }
}

struct PositionQuery<'a> {
    paths: &'a Paths,
    file: &'a OccurrenceFile,
    pattern: &'a Pattern,
    labels: &'a [Label],
}

impl PositionQuery<'_> {
    fn matches(&self, slot: usize, id: usize) -> Option<PositionMatch> {
        let atom = &self.pattern.0[slot];
        let slots = &atom.children;
        let range = self.file.node(id).bounds;
        if slots.is_empty() && atom.absent.is_empty() {
            return Some(PositionMatch {
                range,
                children: Vec::new(),
            });
        }
        let end = self.file.subtree_end(id);
        let children: Vec<_> = std::iter::successors((id + 1 < end).then_some(id + 1), |&child| {
            let next = self.file.subtree_end(child);
            (next < end).then_some(next)
        })
        .map(|child| {
            let node = self.file.node(child);
            let (_, label) = self.paths.paths[node.path as usize - 1];
            (self.labels[label as usize], child)
        })
        .collect();
        if children
            .iter()
            .any(|(label, _)| atom.absent.contains(&label.field))
        {
            return None;
        }
        let mut evaluated = HashMap::new();
        let mut evaluate = |slot, index: usize| {
            let (label, child) = children[index];
            self.pattern.child_matches(slot, label)
                && evaluated
                    .entry((slot, index))
                    .or_insert_with(|| self.matches(slot, child))
                    .is_some()
        };
        let spans = bounds(slots, children.len(), &mut evaluate)?;
        for (&slot, span) in slots.iter().zip(&spans) {
            for child in span.clone() {
                evaluate(slot, child);
            }
        }
        let mut matched = Vec::new();
        for (&slot, span) in slots.iter().zip(spans) {
            for child in span {
                if let Some(Some(result)) = evaluated.remove(&(slot, child)) {
                    matched.push((slot, result));
                }
            }
        }
        Some(PositionMatch {
            range,
            children: matched,
        })
    }
}

impl Paths {
    pub fn branch_positions(
        &self,
        pattern: &Pattern,
        labels: &[Label],
        blobs: &[usize],
        captures: &[Vec<u32>],
        out: &mut [Vec<(u32, u32, u32)>],
    ) {
        self.branch_positions_with_scopes(pattern, labels, blobs, None, captures, out);
    }

    pub fn branch_positions_with_scopes(
        &self,
        pattern: &Pattern,
        labels: &[Label],
        blobs: &[usize],
        scopes: Option<&[LayoutScope]>,
        captures: &[Vec<u32>],
        out: &mut [Vec<(u32, u32, u32)>],
    ) {
        let root = &pattern.0[0].kind;
        let kinds: &[u16] = match root {
            Kind::Exact(id) => std::slice::from_ref(id),
            Kind::Named(ids) => ids,
        };
        for (index, (&blob, result)) in blobs.iter().zip(out).enumerate() {
            let scope = scopes.map(|scopes| &scopes[index]);
            if scope.is_some_and(LayoutScope::is_empty) {
                continue;
            }
            let file = &self.syntax[blob];
            let query = PositionQuery {
                paths: self,
                file,
                pattern,
                labels,
            };
            for kind in kinds {
                for id in file.indices(u32::from(*kind)) {
                    if scope.is_none_or(|scope| scope.intersects(file.node(id as usize).bounds))
                        && let Some(hit) = query.matches(0, id as usize)
                    {
                        hit.emit(0, captures, scope, result);
                    }
                }
            }
        }
    }
}
