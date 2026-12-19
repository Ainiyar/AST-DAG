use super::*;

#[derive(Default)]
struct Postings {
    offsets: Vec<usize>,
    ranges: Vec<(Range, Range)>,
}

/// An occurrence index for the linear anchor paths of one compiled rule in an
/// immutable shard. Store structural candidates; evaluate text predicates when probing.
pub(super) struct Overlay(Vec<Postings>);

impl Overlay {
    pub(super) fn build(
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[Vec<u8>],
        policy: &ProjectionPolicy,
    ) -> Option<Self> {
        let Engine::Graph(graph, _) = engine else {
            return None;
        };
        let Compiled::Indexed(arms, branches, None) = query else {
            return None;
        };
        if !branches.is_empty()
            || arms.is_empty()
            || arms.iter().any(|arm| arm.rule.edges.len() > 3)
        {
            return None;
        }
        let mut postings: Vec<_> = (0..arms.len()).map(|_| Postings::default()).collect();
        let mut candidates = vec![Vec::new(); blobs.len()];
        for (arm, posting) in arms.iter().zip(&mut postings) {
            if arm.captures.iter().all(|id| policy.internal.contains(id)) {
                continue;
            }
            let mut offsets = Vec::with_capacity(blobs.len() + 1);
            let mut ranges = Vec::new();
            offsets.push(0);
            let accepts = |blob: usize, (lo, hi): Range| {
                arm.predicate
                    .as_ref()
                    .is_none_or(|test| test.matches(&sources[blob][lo as usize..hi as usize]))
            };
            if arm.climb == arm.predicate_climb {
                let found = if arm.climb == 0 {
                    graph.positions(&arm.rule, &symbols.labels, blobs, 0)
                } else {
                    graph.guarded_positions(&arm.rule, &symbols.labels, blobs, arm.climb)
                };
                for (&blob, row) in blobs.iter().zip(found) {
                    ranges.extend(
                        row.into_iter()
                            .filter(|&range| accepts(blob, range))
                            .map(|range| (range, range)),
                    );
                    offsets.push(ranges.len());
                }
            } else {
                let found = graph.projected(
                    &arm.rule,
                    &symbols.labels,
                    blobs,
                    &[arm.climb, arm.predicate_climb],
                );
                for (&blob, mut row) in blobs.iter().zip(found) {
                    let operands = row.pop().unwrap();
                    let captures = row.pop().unwrap();
                    ranges.extend(
                        captures
                            .into_iter()
                            .zip(operands)
                            .filter(|&(_, operand)| accepts(blob, operand)),
                    );
                    offsets.push(ranges.len());
                }
            }
            if arm.captures.iter().any(|id| policy.guards.contains_key(id)) {
                for (windows, candidates) in offsets.windows(2).zip(&mut candidates) {
                    candidates.extend(
                        ranges[windows[0]..windows[1]]
                            .iter()
                            .map(|&(range, _)| range),
                    );
                }
            }
            *posting = Postings { offsets, ranges };
        }
        let guard_labels: BTreeSet<_> = policy
            .guards
            .values()
            .flatten()
            .map(|&(id, _, _)| id)
            .collect();
        if !guard_labels.is_empty() {
            let scopes: Vec<_> = candidates
                .into_iter()
                .map(LayoutScope::from_ranges)
                .collect();
            for (arm, posting) in arms.iter().zip(&mut postings) {
                if !posting.offsets.is_empty()
                    || !arm.captures.iter().any(|id| guard_labels.contains(id))
                {
                    continue;
                }
                posting.offsets.reserve_exact(blobs.len() + 1);
                posting.offsets.push(0);
                let literal =
                    arm.predicate
                        .as_deref()
                        .and_then(|predicate| match &predicate.matcher {
                            TextMatcher::Equal(bytes) if !predicate.negated => graph
                                .literal_slot(bytes)
                                .map(|bit| (bit, memchr::memmem::Finder::new(bytes))),
                            _ => None,
                        });
                for (&blob, scope) in blobs.iter().zip(&scopes) {
                    let bytes = &sources[blob];
                    if !scope.is_empty()
                        && literal.as_ref().is_none_or(|(bit, finder)| {
                            graph.file_may_contain(blob, *bit, bytes, finder)
                        })
                    {
                        graph.dag.scoped_route(
                            blob,
                            &arm.rule,
                            scope,
                            arm.climb,
                            arm.predicate_climb,
                            |capture, (lo, hi)| {
                                if arm.predicate.as_ref().is_none_or(|test| {
                                    test.matches(&bytes[lo as usize..hi as usize])
                                }) {
                                    posting.ranges.push((capture, (lo, hi)));
                                }
                            },
                        );
                    }
                    posting.offsets.push(posting.ranges.len());
                }
            }
        }
        Some(Self(postings))
    }

    pub(super) fn select(&self, query: &Compiled, sources: &[Vec<u8>]) -> Matches {
        let Compiled::Indexed(arms, _, _) = query else {
            unreachable!()
        };
        let mut found = vec![Vec::new(); sources.len()];
        for (arm, posting) in arms.iter().zip(&self.0) {
            for ((row, source), window) in found
                .iter_mut()
                .zip(sources)
                .zip(posting.offsets.windows(2))
            {
                for &((lo, hi), (start, end)) in &posting.ranges[window[0]..window[1]] {
                    if arm
                        .predicate
                        .as_ref()
                        .is_none_or(|test| test.matches(&source[start as usize..end as usize]))
                    {
                        row.extend(arm.captures.iter().map(|&id| (id, lo, hi)));
                    }
                }
            }
        }
        for row in &mut found {
            row.sort_unstable();
            row.dedup();
        }
        found
    }

    pub(super) fn retained_bytes(&self) -> usize {
        self.0.capacity() * std::mem::size_of::<Postings>()
            + self
                .0
                .iter()
                .map(|p| {
                    p.offsets.capacity() * std::mem::size_of::<usize>()
                        + p.ranges.capacity() * std::mem::size_of::<(Range, Range)>()
                })
                .sum::<usize>()
    }
}

#[derive(Clone, Copy)]
pub(super) struct Quote {
    pub(super) buy_s: f64,
    pub(super) rent_s: f64,
    pub(super) alternative_s: f64,
    pub(super) peak_bytes: usize,
    pub(super) scratch_bytes: usize,
}

#[derive(Default)]
pub(super) struct Hysteresis {
    pub(super) regret_s: f64,
    next_rent_s: Option<f64>,
}

impl Hysteresis {
    pub(super) fn wants_overlay(&self, price: Quote) -> bool {
        price.rent_s > 0.0
            && self.regret_s + self.next_rent_s.unwrap_or(price.rent_s) >= price.buy_s
    }

    pub(super) fn observe(&mut self, base_s: f64, price: Quote) {
        let rent = (base_s - price.alternative_s).max(0.0);
        self.regret_s += rent;
        // A stable stream converges to its measured incremental cost, while
        // a single delayed request has limited leverage over the next decision.
        let previous = self.next_rent_s.unwrap_or(price.rent_s);
        self.next_rent_s = Some(previous * 0.75 + rent.min(price.rent_s * 2.0) * 0.25);
    }
}
