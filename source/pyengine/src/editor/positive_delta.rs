use super::*;
use crate::rewrite_index::branches::ProjectedBranch;

#[derive(Clone, Copy)]
pub(super) enum SupportLookup {
    Scoped,
    Relational,
}

pub(super) struct PositiveDelta {
    change: ChangedPredicates,
    shared: Compiled,
}

enum ChangedPredicates {
    Separate {
        removed: Compiled,
        added: Compiled,
    },
    Paired {
        before: Vec<ProjectedBranch>,
        after: Vec<ProjectedBranch>,
    },
}

impl PositiveDelta {
    pub(super) fn between(
        before: &Compiled,
        after: &Compiled,
        old: &Definitions,
        new: &Definitions,
        before_policy: &ProjectionPolicy,
        policy: &ProjectionPolicy,
    ) -> Option<Self> {
        if !stable_policy(old, new, before_policy, policy) {
            return None;
        }

        let mut removed = Definitions::new();
        let mut added = Definitions::new();
        let mut shared = Definitions::new();
        for id in changed_labels(old, new) {
            if policy.internal.contains(&id) {
                continue;
            }
            let left = old.get(&id).map_or(&[][..], Vec::as_slice);
            let right = new.get(&id).map_or(&[][..], Vec::as_slice);
            let common: Vec<_> = left
                .iter()
                .filter(|rule| right.binary_search(rule).is_ok())
                .cloned()
                .collect();
            if !common.is_empty() {
                shared.insert(id, common);
            }
            removed.insert(
                id,
                left.iter()
                    .filter(|rule| right.binary_search(rule).is_err())
                    .cloned()
                    .collect(),
            );
            added.insert(
                id,
                right
                    .iter()
                    .filter(|rule| left.binary_search(rule).is_err())
                    .cloned()
                    .collect(),
            );
        }

        // Without a shared capture definition this is a full replacement. The
        // existing label-based executor already avoids redoing unaffected labels.
        if shared.is_empty() {
            return None;
        }
        Some(Self {
            change: ChangedPredicates::Separate {
                removed: select_definitions(before, &removed)?,
                added: select_definitions(after, &added)?,
            },
            shared: select_definitions(after, &shared)?,
        })
    }

    pub(super) fn paired(
        before: &Compiled,
        after: &Compiled,
        old: &Definitions,
        new: &Definitions,
        old_policy: &ProjectionPolicy,
        policy: &ProjectionPolicy,
    ) -> Option<Self> {
        if !stable_policy(old, new, old_policy, policy) {
            return None;
        }
        let changed: BTreeSet<_> = changed_labels(old, new)
            .into_iter()
            .filter(|id| !policy.internal.contains(id))
            .collect();
        if changed.is_empty() {
            return None;
        }
        Some(Self {
            change: ChangedPredicates::Paired {
                before: projected_branches(before, &changed)?,
                after: projected_branches(after, &changed)?,
            },
            // An old-only binding can still denote the same output key as a
            // surviving binding. Recheck only those keys on the new query.
            shared: select_definitions(after, new)?,
        })
    }

    pub(super) fn apply(
        &self,
        mode: SupportLookup,
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        policy: &ProjectionPolicy,
        previous: &mut Matches,
        stages: &mut NativeStages,
    ) -> Changes {
        let changes = self.deltas(
            mode,
            engine,
            query,
            symbols,
            blobs,
            sources,
            policy,
            |index, key| previous[index].binary_search(key).is_ok(),
            stages,
        );
        let start = Instant::now();
        for (old, (removed, added)) in previous.iter_mut().zip(&changes) {
            if !removed.is_empty() {
                old.retain(|key| removed.binary_search(key).is_err());
            }
            if !added.is_empty() {
                old.extend(added);
                old.sort_unstable();
            }
        }
        stages.projection += start.elapsed();
        changes
    }

    pub(super) fn deltas(
        &self,
        mode: SupportLookup,
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        policy: &ProjectionPolicy,
        contains: impl Fn(usize, &Capture) -> bool,
        stages: &mut NativeStages,
    ) -> Changes {
        stages.direct_positive_delta = true;
        let (mut removed, mut added) = match &self.change {
            ChangedPredicates::Separate { removed, added } => (
                select_changed(engine, removed, symbols, blobs, sources, stages),
                select_changed(engine, added, symbols, blobs, sources, stages),
            ),
            ChangedPredicates::Paired { before, after } => {
                let mut removed = vec![Vec::new(); blobs.len()];
                let mut added = vec![Vec::new(); blobs.len()];
                match engine {
                    Engine::Graph(graph, _) => {
                        let [states, deltas, reachable] = graph.paired_branch_positions(
                            before,
                            after,
                            &symbols.labels,
                            blobs,
                            &mut removed,
                            &mut added,
                        );
                        stages.paired_shape_states = states;
                        stages.paired_delta_shapes = deltas;
                        stages.paired_reachable_shapes = reachable;
                    }
                    Engine::Prefix(paths, _) => {
                        stages.paired_occurrence_states = paths.index.paired_branch_positions(
                            before,
                            after,
                            &symbols.labels,
                            blobs,
                            &mut removed,
                            &mut added,
                        );
                    }
                    Engine::LivePrefix(paths, _) => {
                        stages.paired_occurrence_states = paths.index.paired_branch_positions(
                            before,
                            after,
                            &symbols.labels,
                            blobs,
                            &mut removed,
                            &mut added,
                        );
                    }
                    _ => unreachable!(),
                }
                stages.direct_paired_branch = true;
                stages.positive_positions +=
                    removed.iter().chain(&added).map(Vec::len).sum::<usize>();
                (removed, added)
            }
        };
        stages.removed_arm_positions = removed.iter().map(Vec::len).sum();
        stages.added_arm_positions = added.iter().map(Vec::len).sum();

        for (index, (removed, added)) in removed.iter_mut().zip(&mut added).enumerate() {
            // A key supported by a new arm survives an old arm's deletion. An
            // old visible key already passes the unchanged guard policy.
            removed.retain(|key| contains(index, key) && added.binary_search(key).is_err());
            added.retain(|key| !contains(index, key));
        }

        self.keep_shared_supports(mode, engine, symbols, blobs, sources, &mut removed, stages);
        let added = filter_new_findings(
            engine, query, symbols, blobs, sources, policy, added, stages,
        );
        removed.into_iter().zip(added).collect()
    }

    fn keep_shared_supports(
        &self,
        mode: SupportLookup,
        engine: &mut Engine,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        candidates: &mut Matches,
        stages: &mut NativeStages,
    ) {
        let mut selected = Vec::new();
        let mut offsets = Vec::new();
        let mut labels = BTreeSet::new();
        for (i, (&blob, row)) in blobs.iter().zip(&*candidates).enumerate() {
            if !row.is_empty() {
                selected.push(blob);
                offsets.push(i);
                labels.extend(row.iter().map(|key| key.0));
                stages.support_candidate_keys += row.len();
            }
        }
        stages.support_candidate_blobs = selected.len();
        if selected.is_empty() {
            return;
        }

        let supported = match mode {
            SupportLookup::Scoped => {
                let mut out = vec![Vec::new(); selected.len()];
                let scopes: Vec<_> = offsets
                    .iter()
                    .map(|&i| {
                        LayoutScope::from_ranges(
                            candidates[i].iter().map(|&(_, lo, hi)| (lo, hi)).collect(),
                        )
                    })
                    .collect();
                let mut lookup = NativeStages::default();
                engine.select_scoped_guards(
                    &self.shared,
                    symbols,
                    &selected,
                    sources,
                    &labels,
                    &scopes,
                    &mut out,
                    &mut lookup,
                );
                stages.lexical_file_skips += lookup.lexical_file_skips;
                out
            }
            SupportLookup::Relational => engine.select(
                &self.shared,
                symbols,
                &selected,
                sources,
                Some(&labels),
                stages,
            ),
        };
        let start = Instant::now();
        for (i, row) in offsets.into_iter().zip(supported) {
            stages.retained_support_positions += row.len();
            let before = candidates[i].len();
            candidates[i].retain(|key| row.binary_search(key).is_err());
            stages.preserved_by_shared_support += before - candidates[i].len();
        }
        stages.projection += start.elapsed();
    }
}

fn stable_policy(
    old: &Definitions,
    new: &Definitions,
    before: &ProjectionPolicy,
    after: &ProjectionPolicy,
) -> bool {
    before == after
        && after
            .guards
            .values()
            .flatten()
            .all(|(id, _, _)| old.get(id) == new.get(id))
}

pub(super) fn projected_branches(
    query: &Compiled,
    include: &BTreeSet<u32>,
) -> Option<Vec<ProjectedBranch>> {
    let Compiled::Indexed(arms, branches, None) = query else {
        return None;
    };
    let visible = |ids: &[u32]| {
        ids.iter()
            .copied()
            .filter(|id| include.contains(id))
            .collect::<Vec<_>>()
    };
    let mut programs = Vec::new();
    for arm in arms {
        let ids = visible(&arm.captures);
        if ids.is_empty() {
            continue;
        }
        if arm.predicate.is_some() {
            return None;
        }
        let pattern = Pattern::from_chain(arm.rule.name? as u16, &arm.rule.edges);
        let mut captures = vec![Vec::new(); pattern.len()];
        captures[pattern.len() - 1 - arm.climb] = ids;
        programs.push((pattern, captures));
    }
    for arm in branches {
        let captures: Vec<_> = arm.captures.iter().map(|group| visible(group)).collect();
        if captures.iter().any(|group| !group.is_empty()) {
            programs.push((arm.pattern.clone(), captures));
        }
    }
    Some(programs)
}

pub(super) fn structural_projection(
    query: &Compiled,
    definitions: &Definitions,
    policy: &ProjectionPolicy,
) -> Option<Vec<ProjectedBranch>> {
    if !policy.guards.is_empty() {
        return None;
    }
    let labels = definitions
        .keys()
        .copied()
        .filter(|id| !policy.internal.contains(id))
        .collect();
    projected_branches(query, &labels)
}

fn select_definitions(query: &Compiled, keep: &Definitions) -> Option<Compiled> {
    let Compiled::Indexed(arms, branches, None) = query else {
        return None;
    };
    let contains = |id: &u32, rule: &CaptureRule| {
        keep.get(id)
            .is_some_and(|rules| rules.binary_search(rule).is_ok())
    };
    let arms = arms
        .iter()
        .filter_map(|arm| {
            let rule = arm.definition();
            let captures: Vec<_> = arm
                .captures
                .iter()
                .copied()
                .filter(|id| contains(id, &rule))
                .collect();
            (!captures.is_empty()).then(|| Arm {
                captures,
                ..arm.clone()
            })
        })
        .collect();
    let branches = branches
        .iter()
        .filter_map(|arm| {
            let captures: Vec<Vec<_>> = arm
                .captures
                .iter()
                .enumerate()
                .map(|(slot, ids)| {
                    let rule = arm.definition(slot);
                    ids.iter()
                        .copied()
                        .filter(|id| contains(id, &rule))
                        .collect()
                })
                .collect();
            captures
                .iter()
                .any(|group| !group.is_empty())
                .then(|| BranchArm {
                    captures,
                    ..arm.clone()
                })
        })
        .collect();
    Some(Compiled::Indexed(arms, branches, None))
}

fn select_changed(
    engine: &mut Engine,
    query: &Compiled,
    symbols: &Symbols,
    blobs: &[usize],
    sources: &[&[u8]],
    stages: &mut NativeStages,
) -> Matches {
    if matches!(query, Compiled::Indexed(arms, branches, None) if arms.is_empty() && branches.is_empty())
    {
        return vec![Vec::new(); blobs.len()];
    }
    let rows = engine.select(query, symbols, blobs, sources, None, stages);
    stages.positive_positions += rows.iter().map(Vec::len).sum::<usize>();
    rows
}

pub(super) fn filter_new_findings(
    engine: &mut Engine,
    query: &Compiled,
    symbols: &Symbols,
    blobs: &[usize],
    sources: &[&[u8]],
    policy: &ProjectionPolicy,
    mut rows: Matches,
    stages: &mut NativeStages,
) -> Matches {
    let labels: BTreeSet<_> = rows
        .iter()
        .flatten()
        .filter_map(|&(id, _, _)| policy.guards.get(&id))
        .flatten()
        .map(|&(id, _, _)| id)
        .collect();
    if labels.is_empty() {
        return rows;
    }
    let scopes: Vec<_> = rows
        .iter()
        .map(|row| {
            LayoutScope::from_ranges(
                row.iter()
                    .filter_map(|&(id, lo, hi)| policy.guards.contains_key(&id).then_some((lo, hi)))
                    .collect(),
            )
        })
        .collect();
    stages.guard_candidate_files += scopes.iter().filter(|scope| !scope.is_empty()).count();
    engine.select_scoped_guards(
        query, symbols, blobs, sources, &labels, &scopes, &mut rows, stages,
    );
    let start = Instant::now();
    let findings = policy.project(rows);
    stages.projection += start.elapsed();
    findings
}
