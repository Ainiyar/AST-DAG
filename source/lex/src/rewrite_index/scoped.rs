//! Byte intervals constrain occurrence traversal without constraining shape feasibility.

use super::position_work::{layout_range, layout_start};
use super::{Dag, Range, Selector, selected, token_bit};

#[derive(Default)]
pub struct AnchoredGuards {
    labels: Vec<u32>,
    shapes: Vec<u64>,
    root_kinds: u128,
}

impl AnchoredGuards {
    pub fn insert(&mut self, captures: &[u32], kind: u32, shapes: &[u32]) -> bool {
        if self.labels.len()
            + captures
                .iter()
                .filter(|id| !self.labels.contains(id))
                .count()
            > 64
        {
            return false;
        }
        let mut bits = 0;
        for &id in captures {
            let slot = self
                .labels
                .iter()
                .position(|&label| label == id)
                .unwrap_or_else(|| {
                    self.labels.push(id);
                    self.labels.len() - 1
                });
            bits |= 1u64 << slot;
        }
        self.root_kinds |= token_bit(kind);
        for &shape in shapes {
            let shape = shape as usize;
            if self.shapes.len() <= shape {
                self.shapes.resize(shape + 1, 0);
            }
            self.shapes[shape] |= bits;
        }
        true
    }

    fn visit(
        &self,
        dag: &Dag,
        id: u32,
        start: u32,
        scope: &LayoutScope,
        out: &mut Vec<(u32, u32, u32)>,
    ) {
        let layout = &dag.layouts[id as usize];
        let entry = &dag.shapes[layout.shape as usize];
        let range = layout_range(start, layout.width);
        if entry.candidates & self.root_kinds == 0 || !scope.intersects(range) {
            return;
        }
        let mut slots = self.shapes.get(layout.shape as usize).copied().unwrap_or(0);
        if slots != 0 && scope.includes_capture(range) {
            while slots != 0 {
                out.push((
                    self.labels[slots.trailing_zeros() as usize],
                    range.0,
                    range.1,
                ));
                slots &= slots - 1;
            }
        }
        for &(offset, child) in &layout.children {
            self.visit(dag, child, layout_start(start, offset), scope, out);
        }
    }

    pub fn select(
        &self,
        dag: &Dag,
        blob: usize,
        scope: &LayoutScope,
        out: &mut Vec<(u32, u32, u32)>,
    ) {
        if !self.shapes.is_empty()
            && !scope.is_empty()
            && let Some((root, start)) = dag.roots[blob]
        {
            self.visit(dag, root, start, scope, out);
        }
    }
}

#[derive(Default)]
pub struct LayoutScope {
    starts: Vec<u32>,
    max_ends: Vec<u32>,
    overlapping_captures: bool,
}

impl LayoutScope {
    pub fn from_ranges(mut ranges: Vec<Range>) -> Self {
        ranges.sort_unstable();
        let mut scope = Self::default();
        let mut end = 0;
        for (start, hi) in ranges {
            end = end.max(hi);
            scope.starts.push(start);
            scope.max_ends.push(end);
        }
        scope
    }

    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    pub fn overlapping(ranges: Vec<Range>) -> Self {
        Self {
            overlapping_captures: true,
            ..Self::from_ranges(ranges)
        }
    }

    pub(super) fn includes_capture(&self, range: Range) -> bool {
        if self.overlapping_captures {
            self.intersects(range)
        } else {
            self.contains(range)
        }
    }

    pub fn intersects(&self, (start, end): Range) -> bool {
        self.ends_by(end).is_some_and(|hi| hi >= start)
    }

    pub fn contains(&self, (start, end): Range) -> bool {
        self.ends_by(start).is_some_and(|hi| hi >= end)
    }

    pub(super) fn windows(&self) -> impl Iterator<Item = Range> + '_ {
        let mut rest = self
            .starts
            .iter()
            .copied()
            .zip(self.max_ends.iter().copied())
            .peekable();
        std::iter::from_fn(move || {
            let (lo, mut hi) = rest.next()?;
            while rest.peek().is_some_and(|&(start, _)| start <= hi) {
                hi = rest.next().unwrap().1;
            }
            Some((lo, hi))
        })
    }

    fn ends_by(&self, offset: u32) -> Option<u32> {
        let count = self.starts.partition_point(|&start| start <= offset);
        count.checked_sub(1).map(|idx| self.max_ends[idx])
    }
}

struct ScopedRoute<'a> {
    dag: &'a Dag,
    rule: &'a Selector,
    scope: &'a LayoutScope,
    capture_climb: usize,
    predicate_climb: usize,
    site: u32,
}

impl ScopedRoute<'_> {
    fn visit(
        &self,
        id: u32,
        start: u32,
        state: u64,
        ancestors: &mut Vec<Range>,
        emit: &mut impl FnMut(Range, Range),
    ) {
        let layout = &self.dag.layouts[id as usize];
        let entry = &self.dag.shapes[layout.shape as usize];
        let range = layout_range(start, layout.width);
        if entry.candidates & token_bit(self.site) == 0 || !self.scope.intersects(range) {
            return;
        }
        ancestors.push(range);
        if selected(self.rule, entry.shape.site, state) {
            let capture = ancestors[ancestors.len() - 1 - self.capture_climb];
            if self.scope.includes_capture(capture) {
                let predicate = ancestors[ancestors.len() - 1 - self.predicate_climb];
                emit(capture, predicate);
            }
        }
        for (&(edge, _), &(relative, child)) in entry.shape.children.iter().zip(&layout.children) {
            self.visit(
                child,
                layout_start(start, relative),
                self.rule.step(state, edge),
                ancestors,
                emit,
            );
        }
        ancestors.pop();
    }
}

impl Dag {
    pub fn scoped_route(
        &self,
        blob: usize,
        rule: &Selector,
        scope: &LayoutScope,
        capture_climb: usize,
        predicate_climb: usize,
        mut emit: impl FnMut(Range, Range),
    ) {
        if let (Some((root, start)), Some(site)) = (self.roots[blob], rule.name) {
            let route = ScopedRoute {
                dag: self,
                rule,
                scope,
                capture_climb,
                predicate_climb,
                site,
            };
            route.visit(root, start, 0, &mut Vec::new(), &mut emit);
        }
    }
}
