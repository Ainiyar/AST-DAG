use super::positive_delta::{filter_new_findings, projected_branches};
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BilateralProbe {
    Full,
    Scoped,
    Seeded,
}

pub(super) struct ProjectedFiles {
    structural: BilateralPrograms,
    lexical: BTreeSet<u32>,
    old_query: Compiled,
    policy_changes: BTreeSet<u32>,
}

impl ProjectedFiles {
    pub(super) fn compile(
        old: &Compiled,
        new: &Compiled,
        before: &ProjectionPolicy,
        after: &ProjectionPolicy,
    ) -> Option<Self> {
        let (Compiled::Indexed(old_arms, old_branches, None), Compiled::Indexed(new_arms, _, None)) =
            (old, new)
        else {
            return None;
        };
        let lexical: BTreeSet<_> = old_arms
            .iter()
            .chain(new_arms)
            .filter(|arm| arm.predicate.is_some())
            .flat_map(|arm| arm.captures.iter().copied())
            .collect();
        let labels = |query: &Compiled| {
            query
                .definitions()
                .into_keys()
                .filter(|id| !lexical.contains(id))
                .collect()
        };
        let structural = [
            projected_branches(old, &labels(old))?,
            projected_branches(new, &labels(new))?,
        ];
        let mut policy_changes = BTreeSet::new();
        after.changed_from(before, &mut policy_changes);
        Some(Self {
            structural,
            lexical,
            old_query: Compiled::Indexed(old_arms.clone(), old_branches.clone(), None),
            policy_changes,
        })
    }

    pub(super) fn apply(
        &self,
        engine: &mut Engine,
        new: &Compiled,
        symbols: &Symbols,
        files: &mut Vec<(usize, usize)>,
        previous: &[(usize, usize)],
        sources: &[&[u8]],
        current: &mut [BTreeMap<u32, Vec<Range>>],
        changes: &mut BTreeMap<usize, (Vec<Capture>, Vec<Capture>)>,
        policy: &ProjectionPolicy,
        stages: &mut NativeStages,
        probe: BilateralProbe,
    ) {
        let Engine::Graph(graph, _) = engine else {
            return;
        };
        let old: BTreeMap<_, _> = previous.iter().copied().collect();
        let mut edits = Vec::new();
        files.retain(|&(file, blob)| match old.get(&file) {
            Some(&before) => {
                edits.push((file, before, blob));
                false
            }
            None => true,
        });
        if edits.is_empty() {
            return;
        }
        let blobs: Vec<_> = edits.iter().map(|&(_, old, new)| (old, new)).collect();
        let (structural, [skipped, seen]) = graph.paired_file_candidates(
            &self.structural[0],
            &self.structural[1],
            &symbols.labels,
            &blobs,
            true,
        );
        stages.bilateral_files += edits.len();
        stages.bilateral_skipped_layouts += skipped;
        stages.bilateral_examined_layouts += seen;
        let lexical = if self.lexical.is_empty() {
            vec![(Vec::new(), Vec::new()); edits.len()]
        } else {
            let before: Vec<_> = blobs.iter().map(|&(blob, _)| blob).collect();
            let after: Vec<_> = blobs.iter().map(|&(_, blob)| blob).collect();
            let a = engine.select(
                &self.old_query,
                symbols,
                &before,
                sources,
                Some(&self.lexical),
                stages,
            );
            let b = engine.select(new, symbols, &after, sources, Some(&self.lexical), stages);
            a.into_iter()
                .zip(b)
                .map(|(a, b)| range_change(&a, &b))
                .collect()
        };
        for (((file, _, blob), [removed, added]), (lex_removed, lex_added)) in
            edits.into_iter().zip(structural).zip(lexical)
        {
            let removals = removed.into_iter().chain(lex_removed);
            let additions = added.into_iter().chain(lex_added);
            let (dirty, removals, additions) = if probe == BilateralProbe::Seeded {
                let removals: Vec<_> = removals.collect();
                let additions: Vec<_> = additions.collect();
                (
                    DirtyBindings::new(removals.iter().chain(&additions).copied()),
                    removals,
                    additions,
                )
            } else {
                (
                    DirtyBindings::new(removals.chain(additions)),
                    Vec::new(),
                    Vec::new(),
                )
            };
            stages.bilateral_candidate_positions += dirty.rows.len();
            let labels = dirty.findings(policy, &self.policy_changes);
            if labels.is_empty() {
                continue;
            }
            let touches = |key: &Capture| dirty.affects(*key, policy, &self.policy_changes);
            let previous: Vec<_> = labels
                .iter()
                .filter_map(|label| current[file].get(label).map(|ranges| (label, ranges)))
                .flat_map(|(&label, ranges)| ranges.iter().map(move |&(lo, hi)| (label, lo, hi)))
                .filter(touches)
                .collect();
            let newly_matching = if probe == BilateralProbe::Seeded {
                let mut full = BTreeSet::new();
                let mut scoped = BTreeSet::new();
                let mut positive_only = BTreeSet::new();
                let removed: BTreeSet<_> = removals.iter().map(|key| key.0).collect();
                let mut relevant_changes = BTreeSet::new();
                for &label in &labels {
                    if policy.internal.contains(&label) {
                        continue;
                    }
                    if self.policy_changes.contains(&label) {
                        full.insert(label);
                        continue;
                    }
                    let changed_guards = policy
                        .guards
                        .get(&label)
                        .into_iter()
                        .flatten()
                        .map(|&(guard, _, _)| guard)
                        .filter(|guard| dirty.by_label.contains_key(guard));
                    let guards: Vec<_> = changed_guards.collect();
                    if !removed.contains(&label) && guards.is_empty() {
                        // With unchanged policy/guards and no raw removals,
                        // only proven new positive bindings can change output.
                        positive_only.insert(label);
                    } else {
                        scoped.insert(label);
                        relevant_changes.insert(label);
                        relevant_changes.extend(guards);
                    }
                }
                let mut matches = if full.is_empty() {
                    vec![Vec::new()]
                } else {
                    engine.select(new, symbols, &[blob], sources, Some(&full), stages)
                };
                if !scoped.is_empty() {
                    let scope = LayoutScope::overlapping(
                        dirty
                            .rows
                            .iter()
                            .filter_map(|&(label, lo, hi)| {
                                relevant_changes.contains(&label).then_some((lo, hi))
                            })
                            .collect(),
                    );
                    stages.bilateral_scoped_files += 1;
                    engine.select_scoped_captures(
                        new,
                        symbols,
                        &[blob],
                        sources,
                        &scoped,
                        &[scope],
                        &mut matches,
                        stages,
                    );
                }
                let seeds: BTreeSet<_> = additions
                    .iter()
                    .copied()
                    .filter(|key| positive_only.contains(&key.0))
                    .collect();
                stages.bilateral_seeded_positives += seeds.len();
                matches[0].extend(seeds);
                matches[0].sort_unstable();
                matches[0].dedup();
                matches
            } else if probe == BilateralProbe::Scoped && self.policy_changes.is_empty() {
                // A changed positive must equal the result range. A changed
                // guard must equal it or be contained by it. Overlap is a
                // common necessary condition; the label-specific test follows.
                let scope = LayoutScope::overlapping(
                    dirty.rows.iter().map(|&(_, lo, hi)| (lo, hi)).collect(),
                );
                let mut matches = vec![Vec::new()];
                stages.bilateral_scoped_files += 1;
                engine.select_scoped_captures(
                    new,
                    symbols,
                    &[blob],
                    sources,
                    &labels,
                    &[scope],
                    &mut matches,
                    stages,
                );
                matches
            } else {
                engine.select(new, symbols, &[blob], sources, Some(&labels), stages)
            };
            stages.bilateral_positive_probes += newly_matching.iter().map(Vec::len).sum::<usize>();
            let candidates = newly_matching
                .into_iter()
                .map(|mut row| {
                    row.retain(|key| !policy.internal.contains(&key.0) && touches(key));
                    row
                })
                .collect();
            let mut visible = filter_new_findings(
                engine,
                new,
                symbols,
                &[blob],
                sources,
                policy,
                candidates,
                stages,
            );
            let delta = range_change(&previous, &visible.pop().unwrap());
            apply_signed_delta(&mut current[file], &delta);
            record_file_delta(changes, file, delta);
        }
    }
}

struct DirtyBindings {
    rows: BTreeSet<Capture>,
    by_label: BTreeMap<u32, Vec<Range>>,
}

impl DirtyBindings {
    fn new(changed: impl Iterator<Item = Capture>) -> Self {
        let rows: BTreeSet<_> = changed.collect();
        let mut by_label = BTreeMap::<_, Vec<_>>::new();
        for &(label, lo, hi) in &rows {
            by_label.entry(label).or_default().push((lo, hi));
        }
        Self { rows, by_label }
    }

    fn findings(&self, policy: &ProjectionPolicy, policy_changes: &BTreeSet<u32>) -> BTreeSet<u32> {
        let mut labels = policy_changes.clone();
        labels.extend(
            self.by_label
                .keys()
                .filter(|label| !policy.internal.contains(label)),
        );
        labels.extend(policy.guards.iter().filter_map(|(&finding, guards)| {
            guards
                .iter()
                .any(|&(guard, _, _)| self.by_label.contains_key(&guard))
                .then_some(finding)
        }));
        labels
    }

    fn affects(
        &self,
        key: Capture,
        policy: &ProjectionPolicy,
        policy_changes: &BTreeSet<u32>,
    ) -> bool {
        let (label, lo, hi) = key;
        policy_changes.contains(&label)
            || self.rows.contains(&key)
            || policy.guards.get(&label).is_some_and(|guards| {
                guards.iter().any(|&(guard, _, contained)| {
                    if !contained {
                        return self.rows.contains(&(guard, lo, hi));
                    }
                    self.by_label.get(&guard).is_some_and(|keys| {
                        keys[keys.partition_point(|&(start, _)| start < lo)..]
                            .iter()
                            .take_while(|&&(start, _)| start < hi)
                            .any(|&(_, end)| end <= hi)
                    })
                })
            })
    }
}
