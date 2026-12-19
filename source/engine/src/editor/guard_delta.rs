use super::*;

#[derive(Clone, Copy)]
pub(super) enum GuardDeltaMode {
    Scoped,
    Relational,
}

pub(super) struct AddedDenials {
    tests: BTreeMap<u32, Vec<(u32, bool)>>,
    labels: BTreeSet<u32>,
}

enum Existing<'a> {
    Flat(&'a [Capture]),
    ByCapture(&'a BTreeMap<u32, Vec<Range>>),
}

impl<'a> Existing<'a> {
    fn ranges(&self, label: u32) -> Intervals<'a> {
        match self {
            Self::Flat(rows) => Intervals::Captured(rows_for(rows, label)),
            Self::ByCapture(rows) => {
                Intervals::Ranges(rows.get(&label).map_or(&[][..], Vec::as_slice))
            }
        }
    }
}

enum Intervals<'a> {
    Captured(&'a [Capture]),
    Ranges(&'a [Range]),
}

impl Intervals<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Captured(rows) => rows.len(),
            Self::Ranges(rows) => rows.len(),
        }
    }

    fn get(&self, index: usize) -> Range {
        match self {
            Self::Captured(rows) => (rows[index].1, rows[index].2),
            Self::Ranges(rows) => rows[index],
        }
    }

    fn iter(&self) -> impl Iterator<Item = Range> + '_ {
        (0..self.len()).map(|i| self.get(i))
    }

    fn contains(&self, value: &Range) -> bool {
        match self {
            Self::Captured(rows) => rows
                .binary_search_by_key(value, |row| (row.1, row.2))
                .is_ok(),
            Self::Ranges(rows) => rows.binary_search(value).is_ok(),
        }
    }
}

impl AddedDenials {
    // An old visible result remains valid unless one of the newly strengthened
    // exclusion tests rejects it. Existing positive and required predicates
    // must keep the same definitions and capture keys.
    pub(super) fn between(
        old: &Definitions,
        new: &Definitions,
        before: &ProjectionPolicy,
        after: &ProjectionPolicy,
    ) -> Option<Self> {
        let visible = |policy: &ProjectionPolicy, id| !policy.internal.contains(&id);
        for &id in old.keys().chain(new.keys()) {
            if visible(before, id) || visible(after, id) {
                let previous = old.get(&id).filter(|_| visible(before, id));
                let current = new.get(&id).filter(|_| visible(after, id));
                if previous != current {
                    return None;
                }
            }
        }
        let mut plan = Self {
            tests: BTreeMap::new(),
            labels: BTreeSet::new(),
        };
        for &finding in before
            .guards
            .keys()
            .chain(after.guards.keys())
            .collect::<BTreeSet<_>>()
        {
            let earlier = before.guards.get(&finding).map_or(&[][..], Vec::as_slice);
            let later = after.guards.get(&finding).map_or(&[][..], Vec::as_slice);
            if earlier.iter().any(|guard| !later.contains(guard)) {
                return None;
            }
            for &(guard, required, contained) in later {
                let existing = earlier.contains(&(guard, required, contained));
                let previous = old.get(&guard).map_or(&[][..], Vec::as_slice);
                let current = new.get(&guard).map_or(&[][..], Vec::as_slice);
                if existing && previous == current {
                    continue;
                }
                if required
                    || existing
                        && previous
                            .iter()
                            .any(|arm| current.binary_search(arm).is_err())
                {
                    return None;
                }
                plan.tests
                    .entry(finding)
                    .or_default()
                    .push((guard, contained));
                plan.labels.insert(guard);
            }
        }
        (!plan.tests.is_empty()).then_some(plan)
    }

    pub(super) fn apply(
        &self,
        mode: GuardDeltaMode,
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        previous: &mut Matches,
        stages: &mut NativeStages,
    ) -> Changes {
        let removals = self.find_removals(
            mode,
            engine,
            query,
            symbols,
            blobs,
            sources,
            |i| Existing::Flat(&previous[i]),
            stages,
        );
        previous
            .iter_mut()
            .zip(removals)
            .map(|(old, dropped)| {
                if !dropped.is_empty() {
                    old.retain(|key| dropped.binary_search(key).is_err());
                }
                (dropped, Vec::new())
            })
            .collect()
    }

    pub(super) fn online_removals(
        &self,
        mode: GuardDeltaMode,
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        files: &[(usize, usize)],
        sources: &[&[u8]],
        current: &[BTreeMap<u32, Vec<Range>>],
        stages: &mut NativeStages,
    ) -> Vec<Vec<Capture>> {
        let blobs: Vec<_> = files.iter().map(|&(_, id)| id).collect();
        self.find_removals(
            mode,
            engine,
            query,
            symbols,
            &blobs,
            sources,
            |i| Existing::ByCapture(&current[files[i].0]),
            stages,
        )
    }

    fn find_removals<'a>(
        &self,
        mode: GuardDeltaMode,
        engine: &mut Engine,
        query: &Compiled,
        symbols: &Symbols,
        blobs: &[usize],
        sources: &[&[u8]],
        prior: impl Fn(usize) -> Existing<'a>,
        stages: &mut NativeStages,
    ) -> Vec<Vec<Capture>> {
        stages.direct_guard_delta = true;
        let mut selected = Vec::new();
        let mut indices = Vec::new();
        let mut scopes = Vec::new();
        for (i, &blob) in blobs.iter().enumerate() {
            let old = prior(i);
            let scope = match mode {
                GuardDeltaMode::Scoped => {
                    let mut ranges = Vec::new();
                    for &id in self.tests.keys() {
                        ranges.extend(old.ranges(id).iter());
                    }
                    stages.scope_keys_read += ranges.len();
                    LayoutScope::from_ranges(ranges)
                }
                GuardDeltaMode::Relational => {
                    if self.tests.keys().all(|&id| old.ranges(id).len() == 0) {
                        continue;
                    }
                    LayoutScope::from_ranges(vec![(0, sources[blob].len() as u32)])
                }
            };
            if !scope.is_empty() {
                selected.push(blob);
                indices.push(i);
                scopes.push(scope);
            }
        }
        let mut witness_rows = vec![Vec::new(); selected.len()];
        stages.guard_candidate_files += selected.len();
        engine.select_scoped_guards(
            query,
            symbols,
            &selected,
            sources,
            &self.labels,
            &scopes,
            &mut witness_rows,
            stages,
        );

        let join = Instant::now();
        let mut delta = vec![Vec::new(); blobs.len()];
        for (i, witnesses) in indices.into_iter().zip(witness_rows) {
            if witnesses.is_empty() {
                continue;
            }
            let old = prior(i);
            let mut dropped = BTreeSet::new();
            for (&finding, tests) in &self.tests {
                let candidates = old.ranges(finding);
                for &(guard, contained) in tests {
                    let witnesses = Intervals::Captured(rows_for(&witnesses, guard));
                    if contained {
                        contained_join(finding, &candidates, &witnesses, &mut dropped, stages);
                    } else {
                        equality_join(finding, &candidates, &witnesses, &mut dropped, stages);
                    }
                }
            }
            delta[i] = dropped.into_iter().collect();
        }
        stages.projection += join.elapsed();
        delta
    }
}

fn rows_for(rows: &[Capture], label: u32) -> &[Capture] {
    let start = rows.partition_point(|row| row.0 < label);
    let end = rows.partition_point(|row| row.0 <= label);
    &rows[start..end]
}

fn equality_join(
    label: u32,
    findings: &Intervals<'_>,
    witnesses: &Intervals<'_>,
    dropped: &mut BTreeSet<Capture>,
    stages: &mut NativeStages,
) {
    if findings.len() <= witnesses.len() {
        for candidate @ (lo, hi) in findings.iter() {
            stages.finding_keys_probed += 1;
            if witnesses.contains(&candidate) {
                dropped.insert((label, lo, hi));
            }
        }
    } else {
        for witness @ (lo, hi) in witnesses.iter() {
            stages.witness_keys_probed += 1;
            if findings.contains(&witness) {
                dropped.insert((label, lo, hi));
            }
        }
    }
}

fn contained_join(
    label: u32,
    findings: &Intervals<'_>,
    witnesses: &Intervals<'_>,
    dropped: &mut BTreeSet<Capture>,
    stages: &mut NativeStages,
) {
    if witnesses.len() == 0 || findings.len() == 0 {
        return;
    }
    let mut findings: Vec<_> = findings.iter().collect();
    findings.sort_unstable_by_key(|row| row.1);
    let mut witnesses: Vec<_> = witnesses.iter().collect();
    // At an equal end, defer zero-width witnesses at the candidate endpoint.
    witnesses.sort_unstable_by_key(|&(lo, hi)| (hi, lo));
    let mut witnesses = witnesses.into_iter().peekable();
    let mut latest_start = None;
    for (lo, hi) in findings {
        stages.finding_keys_probed += 1;
        while witnesses
            .peek()
            .is_some_and(|&(start, end)| end < hi || (end == hi && start < hi))
        {
            let (start, _) = witnesses.next().unwrap();
            latest_start = Some(latest_start.map_or(start, |previous: u32| previous.max(start)));
            stages.witness_keys_probed += 1;
        }
        if latest_start.is_some_and(|start| start >= lo) {
            dropped.insert((label, lo, hi));
        }
    }
}
