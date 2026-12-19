use super::*;

impl Pattern {
    pub(crate) fn from_chain(leaf: u16, edges: &[Label]) -> Self {
        let atoms = (0..=edges.len())
            .map(|slot| {
                let kind = edges.get(slot).map_or(leaf, |edge| edge.parent);
                let field = slot.checked_sub(1).and_then(|parent| {
                    let field = edges[parent].field;
                    (field != 0).then_some(field)
                });
                Atom {
                    kind: Kind::Exact(kind),
                    field,
                    absent: Vec::new(),
                    children: (slot < edges.len())
                        .then_some(slot + 1)
                        .into_iter()
                        .collect(),
                }
            })
            .collect();
        Self(atoms)
    }
}

struct ProjectionDelta {
    old_only: Vec<u32>,
    new_only: Vec<u32>,
    children: Vec<(usize, Rc<Self>)>,
}

pub(crate) type ProjectedBranch = (Pattern, Vec<Vec<u32>>);

#[derive(PartialEq, Eq, Hash)]
struct View {
    query: u32,
    captures: Vec<u32>,
    children: Vec<Option<u32>>,
}

#[derive(Default)]
struct Views {
    ids: HashMap<Rc<View>, u32>,
    views: Vec<Rc<View>>,
}

impl Views {
    fn compile(&mut self, branches: &[ProjectedBranch], local: &mut LocalPlans) -> Vec<u32> {
        let mut roots = Vec::new();
        for (pattern, captures) in branches {
            let queries = local.compile(pattern);
            let mut nodes = vec![None; pattern.len()];
            for (index, atom) in pattern.0.iter().enumerate().rev() {
                let children: Vec<_> = atom.children.iter().map(|&child| nodes[child]).collect();
                if captures[index].is_empty() && children.iter().all(Option::is_none) {
                    continue;
                }
                let mut captures = captures[index].clone();
                normalize(&mut captures);
                let view = View {
                    query: queries[index],
                    captures,
                    children,
                };
                let id = self.ids.get(&view).copied().unwrap_or_else(|| {
                    let id = self.views.len() as u32;
                    let view = Rc::new(view);
                    self.views.push(view.clone());
                    self.ids.insert(view, id);
                    id
                });
                nodes[index] = Some(id);
            }
            roots.extend(nodes[0]);
        }
        normalize(&mut roots);
        roots
    }
}

fn normalize(ids: &mut Vec<u32>) {
    ids.sort_unstable();
    ids.dedup();
}

type Reach = (Vec<u32>, Vec<u32>);
type State = (u32, Reach);
type ChildStates = std::collections::BTreeMap<usize, Reach>;
type StateMemo = HashMap<State, Option<Rc<ProjectionDelta>>>;

fn advance(
    views: &[Rc<View>],
    (before, after): &Reach,
    mut qualify: impl FnMut(u32) -> Option<SlotMatches>,
) -> (Reach, ChildStates) {
    let mut child_states = ChildStates::new();
    let mut old = Vec::new();
    let mut new = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < before.len() || j < after.len() {
        let left = before.get(i).copied().unwrap_or(u32::MAX);
        let right = after.get(j).copied().unwrap_or(u32::MAX);
        let id = left.min(right);
        let a = left == id;
        let b = right == id;
        i += usize::from(a);
        j += usize::from(b);
        let view = &views[id as usize];
        if let Some(matched) = qualify(view.query) {
            if a {
                old.extend(&view.captures);
            }
            if b {
                new.extend(&view.captures);
            }
            for &(slot, index) in matched.iter() {
                if let Some(child) = view.children[slot] {
                    let (old_side, new_side) = child_states.entry(index).or_default();
                    if a {
                        old_side.push(child);
                    }
                    if b {
                        new_side.push(child);
                    }
                }
            }
        }
    }
    normalize(&mut old);
    normalize(&mut new);
    for (a, b) in child_states.values_mut() {
        normalize(a);
        normalize(b);
    }
    (super::super::range_change(&old, &new), child_states)
}

struct PairedProjection<'a> {
    dag: &'a Dag,
    labels: &'a [Label],
    views: &'a [Rc<View>],
    local: &'a mut LocalPlans,
    states: &'a mut StateMemo,
}

impl PairedProjection<'_> {
    fn difference(&mut self, state: State) -> Option<Rc<ProjectionDelta>> {
        let (shape, reach) = &state;
        if reach.0 == reach.1 {
            return None;
        }
        if let Some(plan) = self.states.get(&state) {
            return plan.clone();
        }
        let children = &self.dag.shapes[*shape as usize].shape.children;
        let ((old_only, new_only), child_states) = advance(self.views, reach, |query| {
            self.local.matches(self.dag, self.labels, query, *shape)
        });
        let mut narrow = Vec::new();
        for (index, reach) in child_states {
            if let Some(plan) = self.difference((children[index].1, reach)) {
                narrow.push((index, plan));
            }
        }
        let plan =
            (!old_only.is_empty() || !new_only.is_empty() || !narrow.is_empty()).then(|| {
                Rc::new(ProjectionDelta {
                    old_only,
                    new_only,
                    children: narrow,
                })
            });
        self.states.insert(state, plan.clone());
        plan
    }
}

struct OccurrenceViews<'a> {
    paths: &'a Paths,
    file: &'a OccurrenceFile,
    labels: &'a [Label],
    views: &'a [Rc<View>],
    patterns: &'a [Rc<LocalPattern>],
    matches: HashMap<(u32, usize), Option<SlotMatches>>,
    states: usize,
}

impl OccurrenceViews<'_> {
    fn qualify(&mut self, query: u32, node: usize) -> Option<SlotMatches> {
        if let Some(cached) = self.matches.get(&(query, node)) {
            return cached.clone();
        }
        let pattern = self.patterns[query as usize].clone();
        if pattern.children.is_empty() && pattern.absent.is_empty() {
            return Some(Rc::from([]));
        }
        let end = self.file.subtree_end(node);
        let children: Vec<_> =
            std::iter::successors((node + 1 < end).then_some(node + 1), |&child| {
                let next = self.file.subtree_end(child);
                (next < end).then_some(next)
            })
            .map(|child| {
                let (_, edge) = self.paths.paths[self.file.path_id(child) as usize - 1];
                (self.labels[edge as usize], child)
            })
            .collect();
        let result = if children
            .iter()
            .any(|(edge, _)| pattern.absent.contains(&edge.field))
        {
            None
        } else {
            let slots: Vec<_> = (0..pattern.children.len()).collect();
            let mut accepts = |slot: usize, index: usize| {
                let (edge, child) = children[index];
                let (field, child_query) = pattern.children[slot];
                field.is_none_or(|field| field == edge.field)
                    && self.patterns[child_query as usize].kind.accepts(edge.child)
                    && self.qualify(child_query, child).is_some()
            };
            bounds(&slots, children.len(), &mut accepts).map(|spans| {
                let mut matches = Vec::new();
                for (slot, span) in spans.into_iter().enumerate() {
                    matches.extend(
                        span.filter(|&index| accepts(slot, index))
                            .map(|index| (slot, children[index].1)),
                    );
                }
                SlotMatches::from(matches)
            })
        };
        self.matches.insert((query, node), result.clone());
        result
    }

    fn visit(&mut self, node: usize, reach: &Reach, before: &mut Rows, after: &mut Rows) {
        if reach.0 == reach.1 {
            return;
        }
        self.states += 1;
        let ((old, new), children) = advance(self.views, reach, |query| self.qualify(query, node));
        if !old.is_empty() || !new.is_empty() {
            let (lo, hi) = self.file.node(node).bounds;
            before.extend(old.into_iter().map(|capture| (capture, lo, hi)));
            after.extend(new.into_iter().map(|capture| (capture, lo, hi)));
        }
        for (child, reach) in children {
            self.visit(child, &reach, before, after);
        }
    }
}

impl Paths {
    pub(crate) fn paired_branch_positions(
        &self,
        old: &[ProjectedBranch],
        new: &[ProjectedBranch],
        labels: &[Label],
        blobs: &[usize],
        before: &mut [Rows],
        after: &mut [Rows],
    ) -> usize {
        let mut views = Views::default();
        let mut patterns = LocalPlans::default();
        let old = views.compile(old, &mut patterns);
        let new = views.compile(new, &mut patterns);
        let mut kinds = Vec::new();
        for &root in old.iter().chain(&new) {
            let query = views.views[root as usize].query;
            match &patterns.patterns[query as usize].kind {
                Kind::Exact(kind) => kinds.push(u32::from(*kind)),
                Kind::Named(choices) => kinds.extend(choices.iter().map(|&kind| u32::from(kind))),
            }
        }
        normalize(&mut kinds);
        let by_kind: Vec<_> = kinds
            .into_iter()
            .filter_map(|kind| {
                let roots = |ids: &[u32]| {
                    ids.iter()
                        .copied()
                        .filter(|&id| {
                            let query = views.views[id as usize].query;
                            patterns.patterns[query as usize].kind.accepts(kind as u16)
                        })
                        .collect::<Vec<_>>()
                };
                let reach = (roots(&old), roots(&new));
                (reach.0 != reach.1).then_some((kind, reach))
            })
            .collect();
        let mut states = 0;
        for ((&blob, before), after) in blobs.iter().zip(before).zip(after) {
            let file = &self.syntax[blob];
            let mut query = OccurrenceViews {
                paths: self,
                file,
                labels,
                views: &views.views,
                patterns: &patterns.patterns,
                matches: HashMap::new(),
                states: 0,
            };
            for (kind, reach) in &by_kind {
                for node in file.indices(*kind) {
                    query.visit(node as usize, reach, before, after);
                }
            }
            before.sort_unstable();
            before.dedup();
            after.sort_unstable();
            after.dedup();
            states += query.states;
        }
        states
    }
}

struct LayoutDifferences<'a> {
    dag: &'a Dag,
    local: &'a HashMap<u32, Rc<ProjectionDelta>>,
    reachable: &'a [bool],
}

type Rows = Vec<(u32, u32, u32)>;

struct PairedFiles<'a> {
    dag: &'a Dag,
    labels: &'a [Label],
    views: &'a [Rc<View>],
    local: &'a mut LocalPlans,
    roots: HashMap<u32, Reach>,
    kinds: [u128; 2],
    dirty_kinds: u128,
    live_roots: Option<[HashMap<u32, bool>; 2]>,
    skipped_layouts: usize,
    examined_layout_pairs: usize,
}

type Site = Option<(u32, u32)>;

impl PairedFiles<'_> {
    fn may_capture(&mut self, side: usize, shape: u32) -> bool {
        let entry = &self.dag.shapes[shape as usize];
        if entry.candidates & self.kinds[side] == 0 {
            return false;
        }
        let Some(cache) = &self.live_roots else {
            return true;
        };
        if let Some(&known) = cache[side].get(&shape) {
            return known;
        }
        let local = entry
            .shape
            .site
            .and_then(|kind| self.roots.get(&kind))
            .is_some_and(|arms| {
                let programs = if side == 0 { &arms.0 } else { &arms.1 };
                programs.iter().any(|&id| {
                    self.local
                        .matches(self.dag, self.labels, self.views[id as usize].query, shape)
                        .is_some()
                })
            });
        let live = local
            || entry
                .shape
                .children
                .iter()
                .any(|&(_, child)| self.may_capture(side, child));
        self.live_roots.as_mut().unwrap()[side].insert(shape, live);
        live
    }

    fn visit(
        &mut self,
        before: Site,
        after: Site,
        (mut old, mut new): Reach,
        rows: &mut [Rows; 2],
    ) {
        if before == after && old == new {
            let unchanged = before.is_none_or(|(id, _)| {
                let shape = self.dag.layouts[id as usize].shape;
                self.dag.shapes[shape as usize].candidates & self.dirty_kinds == 0
            });
            if unchanged {
                self.skipped_layouts += 1;
                return;
            }
        }
        let sides = [before, after];
        if [&old, &new].into_iter().enumerate().all(|(i, incoming)| {
            sides[i].is_none_or(|(id, _)| {
                let shape = self.dag.layouts[id as usize].shape;
                incoming.is_empty() && !self.may_capture(i, shape)
            })
        }) {
            return;
        }
        self.examined_layout_pairs += 1;
        let mut child_states: [HashMap<usize, Vec<u32>>; 2] = Default::default();
        let mut local_captures = [Vec::new(), Vec::new()];
        for (side, incoming) in [&mut old, &mut new].into_iter().enumerate() {
            let Some((id, _)) = sides[side] else {
                continue;
            };
            let layout = &self.dag.layouts[id as usize];
            if let Some(roots) = self.dag.shapes[layout.shape as usize]
                .shape
                .site
                .and_then(|kind| self.roots.get(&kind))
            {
                incoming.extend(if side == 0 { &roots.0 } else { &roots.1 });
                normalize(incoming);
            }
            for &view_id in incoming.iter() {
                let view = &self.views[view_id as usize];
                if let Some(matched) =
                    self.local
                        .matches(self.dag, self.labels, view.query, layout.shape)
                {
                    local_captures[side].extend_from_slice(&view.captures);
                    for &(slot, index) in matched.iter() {
                        if let Some(child) = view.children[slot] {
                            child_states[side].entry(index).or_default().push(child);
                        }
                    }
                }
            }
            normalize(&mut local_captures[side]);
        }
        if let (Some((a, x)), Some((b, y))) = (before, after)
            && x == y
            && self.dag.layouts[a as usize].width == self.dag.layouts[b as usize].width
        {
            let (old, new) = super::super::range_change(&local_captures[0], &local_captures[1]);
            local_captures = [old, new];
        }
        for side in 0..2 {
            if let Some((id, offset)) = sides[side]
                && !local_captures[side].is_empty()
            {
                let (lo, hi) = layout_range(offset, self.dag.layouts[id as usize].width);
                rows[side].extend(local_captures[side].iter().map(|&label| (label, lo, hi)));
            }
        }
        let children = sides
            .map(|site| site.map_or(&[][..], |(id, _)| &self.dag.layouts[id as usize].children));
        for index in 0..children[0].len().max(children[1].len()) {
            let child: [Site; 2] = std::array::from_fn(|side| {
                let &(relative, child) = children[side].get(index)?;
                Some((child, layout_start(sides[side].unwrap().1, relative)))
            });
            let [left, right] = child_states.each_mut().map(|program| {
                let mut incoming = program.remove(&index).unwrap_or_default();
                normalize(&mut incoming);
                incoming
            });
            self.visit(child[0], child[1], (left, right), rows);
        }
    }
}

impl Factored {
    pub(crate) fn paired_file_candidates(
        &mut self,
        old: &[ProjectedBranch],
        new: &[ProjectedBranch],
        labels: &[Label],
        files: &[(usize, usize)],
        live_roots: bool,
    ) -> (Vec<[Rows; 2]>, [usize; 2]) {
        let mut views = Views::default();
        let old = views.compile(old, &mut self.branch_local);
        let new = views.compile(new, &mut self.branch_local);
        let mut traversal = PairedFiles {
            dag: &self.dag,
            labels,
            views: &views.views,
            local: &mut self.branch_local,
            roots: HashMap::new(),
            kinds: [0; 2],
            dirty_kinds: 0,
            live_roots: live_roots.then(Default::default),
            skipped_layouts: 0,
            examined_layout_pairs: 0,
        };
        for &kind in self.reverse.sites.keys() {
            let a = matching_roots(&views, traversal.local, &old, kind);
            let b = matching_roots(&views, traversal.local, &new, kind);
            if a == b && a.is_empty() {
                continue;
            }
            if a != b {
                traversal.dirty_kinds |= token_bit(kind);
            }
            if !a.is_empty() {
                traversal.kinds[0] |= token_bit(kind);
            }
            if !b.is_empty() {
                traversal.kinds[1] |= token_bit(kind);
            }
            traversal.roots.insert(kind, (a, b));
        }
        let mut output = Vec::with_capacity(files.len());
        for &(a, b) in files {
            let mut rows = [Vec::new(), Vec::new()];
            traversal.visit(
                self.dag.roots[a],
                self.dag.roots[b],
                Reach::default(),
                &mut rows,
            );
            for side in &mut rows {
                side.sort_unstable();
                side.dedup();
            }
            output.push(rows);
        }
        (
            output,
            [traversal.skipped_layouts, traversal.examined_layout_pairs],
        )
    }
}

#[derive(Default)]
pub(crate) struct PersistentPair {
    views: Views,
    states: StateMemo,
    programs: HashMap<u32, Reach>,
    roots: HashMap<u32, Rc<ProjectionDelta>>,
    reachable: Vec<bool>,
    marked: usize,
}

fn matching_roots(views: &Views, local: &LocalPlans, ids: &[u32], kind: u32) -> Vec<u32> {
    ids.iter()
        .copied()
        .filter(|&id| {
            let query = views.views[id as usize].query;
            local.patterns[query as usize].kind.accepts(kind as u16)
        })
        .collect()
}

impl PersistentPair {
    fn project(
        &mut self,
        graph: &mut Factored,
        old: &[ProjectedBranch],
        new: &[ProjectedBranch],
        labels: &[Label],
        blobs: &[usize],
        before: &mut [Rows],
        after: &mut [Rows],
    ) -> [usize; 3] {
        if self.states.len() > 131_072 {
            // Root certificates retain their shared nodes. The memo is only a
            // shortcut for recomputing local state when a program changes.
            self.states.clear();
        }
        let old = self.views.compile(old, &mut graph.branch_local);
        let new = self.views.compile(new, &mut graph.branch_local);
        let through = self.reachable.len();
        let memo_before = self.states.len();
        let mut dirty = std::collections::BTreeSet::new();
        for (&kind, sites) in &graph.reverse.sites {
            let reach = (
                matching_roots(&self.views, &graph.branch_local, &old, kind),
                matching_roots(&self.views, &graph.branch_local, &new, kind),
            );
            let previous = self.programs.get(&kind);
            let same = previous == Some(&reach) || (previous.is_none() && reach.0 == reach.1);
            let start = if same {
                sites.partition_point(|&shape| (shape as usize) < through)
            } else {
                0
            };
            if reach.0 == reach.1 && previous.is_none() {
                continue;
            }
            let mut pair = PairedProjection {
                dag: &graph.dag,
                labels,
                views: &self.views.views,
                local: &mut graph.branch_local,
                states: &mut self.states,
            };
            for &shape in &sites[start..] {
                let prior = self.roots.contains_key(&shape);
                if let Some(plan) = pair.difference((shape, reach.clone())) {
                    self.roots.insert(shape, plan);
                } else {
                    self.roots.remove(&shape);
                }
                if (shape as usize) < through && prior != self.roots.contains_key(&shape) {
                    dirty.insert(shape);
                }
            }
            if reach.0 == reach.1 {
                self.programs.remove(&kind);
            } else if !same {
                self.programs.insert(kind, reach);
            }
        }

        // Shapes are child-before-parent. Propagation visits only old shapes
        // with a changed root predicate or a changed reachable child.
        while let Some(shape) = dirty.pop_first() {
            let reachable = self.can_reach(&graph.dag, shape);
            let old = &mut self.reachable[shape as usize];
            if *old != reachable {
                *old = reachable;
                if reachable {
                    self.marked += 1;
                } else {
                    self.marked -= 1;
                }
                dirty.extend(
                    graph.reverse.parents[shape as usize]
                        .iter()
                        .map(|&(parent, _)| parent)
                        .filter(|&parent| (parent as usize) < through),
                );
            }
        }
        for id in through..graph.dag.shapes.len() {
            let reachable = self.can_reach(&graph.dag, id as u32);
            self.reachable.push(reachable);
            self.marked += usize::from(reachable);
        }
        let differences = LayoutDifferences {
            dag: &graph.dag,
            local: &self.roots,
            reachable: &self.reachable,
        };
        differences.positions(blobs, before, after);
        graph.branch_local.trim(&graph.dag, &graph.reverse);
        [
            self.states.len() - memo_before,
            self.roots.len(),
            self.marked,
        ]
    }

    fn can_reach(&self, dag: &Dag, shape: u32) -> bool {
        self.roots.contains_key(&shape)
            || dag.shapes[shape as usize]
                .shape
                .children
                .iter()
                .any(|&(_, child)| self.reachable[child as usize])
    }
}

impl LayoutDifferences<'_> {
    fn positions(&self, blobs: &[usize], before: &mut [Rows], after: &mut [Rows]) {
        for ((&blob, left), right) in blobs.iter().zip(before).zip(after) {
            if let Some((id, offset)) = self.dag.roots[blob]
                && self.reachable[self.dag.layouts[id as usize].shape as usize]
            {
                self.visit(id, offset, left, right);
            }
            left.sort_unstable();
            left.dedup();
            right.sort_unstable();
            right.dedup();
        }
    }

    fn emit(
        &self,
        id: u32,
        offset: u32,
        plan: &ProjectionDelta,
        before: &mut Rows,
        after: &mut Rows,
    ) {
        let layout = &self.dag.layouts[id as usize];
        if !plan.old_only.is_empty() || !plan.new_only.is_empty() {
            let (lo, hi) = layout_range(offset, layout.width);
            before.extend(plan.old_only.iter().map(|&capture| (capture, lo, hi)));
            after.extend(plan.new_only.iter().map(|&capture| (capture, lo, hi)));
        }
        for (index, plan) in &plan.children {
            let (relative, child) = layout.children[*index];
            self.emit(child, layout_start(offset, relative), plan, before, after);
        }
    }

    fn visit(&self, id: u32, offset: u32, before: &mut Rows, after: &mut Rows) {
        let layout = &self.dag.layouts[id as usize];
        if let Some(plan) = self.local.get(&layout.shape) {
            self.emit(id, offset, plan, before, after);
        }
        for &(relative, child) in &layout.children {
            let shape = self.dag.layouts[child as usize].shape;
            if self.reachable[shape as usize] {
                self.visit(child, layout_start(offset, relative), before, after);
            }
        }
    }
}

impl Factored {
    pub(crate) fn paired_branch_positions(
        &mut self,
        old: &[ProjectedBranch],
        new: &[ProjectedBranch],
        labels: &[Label],
        blobs: &[usize],
        before: &mut [Rows],
        after: &mut [Rows],
    ) -> [usize; 3] {
        if let Some(mut cache) = self.persistent_pair.take() {
            let measured = cache.project(self, old, new, labels, blobs, before, after);
            self.persistent_pair = Some(cache);
            return measured;
        }
        let mut views = Views::default();
        let old = views.compile(old, &mut self.branch_local);
        let new = views.compile(new, &mut self.branch_local);
        let mut memo = StateMemo::new();
        let mut pair = PairedProjection {
            dag: &self.dag,
            labels,
            views: &views.views,
            local: &mut self.branch_local,
            states: &mut memo,
        };
        let mut local = HashMap::new();
        for (&kind, sites) in &self.reverse.sites {
            let roots = |ids: &[u32]| {
                ids.iter()
                    .copied()
                    .filter(|&id| {
                        let query = pair.views[id as usize].query;
                        pair.local.patterns[query as usize]
                            .kind
                            .accepts(kind as u16)
                    })
                    .collect::<Vec<_>>()
            };
            let (a, b) = (roots(&old), roots(&new));
            if a != b {
                for &shape in sites {
                    if self
                        .active_shapes
                        .as_ref()
                        .is_some_and(|active| active[shape as usize] == 0)
                    {
                        continue;
                    }
                    if let Some(plan) = pair.difference((shape, (a.clone(), b.clone()))) {
                        local.insert(shape, plan);
                    }
                }
            }
        }
        let states = pair.states.len();
        let mut reachable = vec![false; self.dag.shapes.len()];
        let mut agenda = Vec::new();
        for &id in local.keys() {
            reachable[id as usize] = true;
            agenda.push(id);
        }
        let mut marked = agenda.len();
        while let Some(id) = agenda.pop() {
            for &(parent, _) in &self.reverse.parents[id as usize] {
                if !reachable[parent as usize] {
                    marked += 1;
                    reachable[parent as usize] = true;
                    agenda.push(parent);
                }
            }
        }
        let differences = LayoutDifferences {
            dag: &self.dag,
            local: &local,
            reachable: &reachable,
        };
        differences.positions(blobs, before, after);
        self.branch_local.trim(&self.dag, &self.reverse);
        [states, local.len(), marked]
    }
}
