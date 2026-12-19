//! Sparse inverted lists for local capture atoms, independent of grammar shapes.
use super::*;

const KIND_MASK: u16 = 0x1ff;
const ERROR_KIND: u16 = KIND_MASK;

fn edge(kind: u16, field: u16) -> u16 {
    let code = if kind == u16::MAX { ERROR_KIND } else {
        assert!(kind < ERROR_KIND - 1);
        kind + 1
    };
    assert!(field < (1 << 7));
    code | (field << 9)
}

struct Route {
    kinds: Vec<u16>,
    mask: u32,
    context: u32,
    capture: u32,
}

pub(super) struct Plan {
    routes: Vec<Route>,
    names: CaptureNames,
}

impl Plan {
    pub(super) fn read(rule: &Path, language: &Language, depth: usize) -> Option<Self> {
        if ["branches.tsv", "text.tsv", "fallback.scm"]
            .iter()
            .any(|extension| !optional_arms(rule, extension).trim().is_empty())
        {
            return None;
        }
        Self::local_paths(rule, language, depth)
    }

    pub(super) fn local_paths(rule:&Path, language:&Language, depth:usize) -> Option<Self> {
        let source = fs::read_to_string(rule.with_extension("tsv")).unwrap();
        if source.trim().is_empty()
            && !fs::read_to_string(rule.with_extension("scm")).unwrap().trim().is_empty()
        {
            return None;
        }
        let rows = source.lines().map(|row| row.split('\t').collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let mut names = CaptureNames::default();
        names.register(rows.iter().map(|row| row[0]));
        fn kind(flavor: &str, name: &str, language: &Language) -> Option<u16> {
            let named = match flavor {
                "named" => true,
                "token" => false,
                _ => return None,
            };
            let id = language.id_for_node_kind(name, named);
            language.node_kind_for_id(id).filter(|actual| *actual == name).map(|_| id)
        }
        let mut routes = Vec::with_capacity(rows.len());
        for row in rows {
            let [capture, path @ .., "", "0"] = row.as_slice() else { return None };
            let [ancestors @ .., child_flavor, child_kind] = path else { return None };
            if ancestors.len() % 3 != 0 || ancestors.len() / 3 > depth { return None; }
            let child = (*child_flavor, *child_kind);
            let mut mask = 0u32;
            let mut context = 0u32;
            for (i, description) in ancestors.rchunks_exact(3).enumerate() {
                let [flavor, name, field] = description else { unreachable!() };
                let parent_kind = kind(flavor, name, language)?;
                let (part_mask, field_id) = if field.is_empty() {
                    (KIND_MASK, 0)
                } else {
                    (u16::MAX, language.field_id_for_name(field)?.get())
                };
                mask |= u32::from(part_mask) << (16 * i);
                context |= u32::from(edge(parent_kind, field_id)) << (16 * i);
            }
            let kinds = if child == ("named", "_") {
                (0..u16::try_from(language.node_kind_count()).ok()?)
                    .filter(|&id| language.node_kind_is_named(id))
                    .chain([u16::MAX]) // Tree-sitter assigns ERROR this symbol.
                    .collect()
            } else {
                vec![kind(child.0, child.1, language)?]
            };
            routes.push(Route { kinds, mask, context, capture: names.ids[*capture] });
        }
        Some(Self { routes, names })
    }

    pub(super) fn is_empty(&self) -> bool {
        self.routes.is_empty()
    }
}

#[derive(Clone, Copy)]
struct Posting {
    start: u32,
    blob: u16,
    width: u16,
    context: u32,
}

#[derive(Default)]
pub(super) struct Index {
    deep: bool,
    file_only: bool,
    bitmap: HashMap<(u16,u16), Vec<u64>>,
    lists: HashMap<u16, Vec<Posting>>,
    wide: HashMap<(u16, usize), (u32, u32)>,
}

impl Index {
    pub(super) fn new(deep: bool, language: &Language) -> Self {
        assert!(language.node_kind_count() <= usize::from(ERROR_KIND - 1));
        assert!(language.field_count() < (1 << 7));
        assert_eq!(std::mem::size_of::<Posting>(), 12);
        Self { deep, file_only:std::env::var_os("R5_FILES").is_some(), ..Self::default() }
    }

    pub(super) fn add(&mut self, blob: usize, tree: &Tree) {
        let mut cursor = tree.walk();
        let mut parents = Vec::<(u16, u16)>::new();
        let blob = u32::try_from(blob).expect("too many source blobs");
        loop {
            let node = cursor.node();
            let kind = node.kind_id();
            let field = cursor.field_id().map_or(0, |value| value.get());
            let near = parents.last().map_or(0, |&(parent, _)| edge(parent, field));
            if self.file_only {
                let offset=blob as usize/64;
                let bits=self.bitmap.entry((kind,near)).or_default();
                if bits.len()<=offset { bits.resize(offset+1,0); }
                bits[offset]|=1u64<<(blob%64);
            } else {
            let far = if self.deep && parents.len() >= 2 {
                edge(parents[parents.len() - 2].0, parents[parents.len() - 1].1)
            } else { 0 };
            let context = u32::from(near) | (u32::from(far) << 16);
            let start = u32::try_from(node.start_byte()).expect("source offset exceeds u32");
            let end = u32::try_from(node.end_byte()).expect("source offset exceeds u32");
            let width = end - start;
            let short_blob = u16::try_from(blob).unwrap_or(u16::MAX);
            let short_width = u16::try_from(width).unwrap_or(u16::MAX);
            let list = self.lists.entry(kind).or_default();
            if short_blob == u16::MAX || short_width == u16::MAX {
                self.wide.insert((kind, list.len()), (blob, width));
            }
            list.push(Posting { start, blob: short_blob, width: short_width, context });

            }
            if cursor.goto_first_child() {
                parents.push((kind, field));
                continue;
            }
            loop {
                if cursor.goto_next_sibling() {
                    break;
                }
                if !cursor.goto_parent() {
                    return;
                }
                parents.pop();
            }
        }
    }

    pub(super) fn finish(&mut self) {
        for bits in self.bitmap.values_mut() { bits.shrink_to_fit(); }
        for postings in self.lists.values_mut() {
            postings.shrink_to_fit();
        }
    }

    /// Both endpoints share one forward cursor per requested kind. Index::add
    /// appends blobs in order, so only the current blob's rows need to be kept.
    pub(super) fn stream_pair(
        &self,
        plans: [Plan; 2],
        nblobs: usize,
        capture_scope: Option<&BTreeSet<&str>>,
        mut visit: impl FnMut(usize, Vec<Capture>, Vec<Capture>, &CaptureNames, &CaptureNames),
    ) {
        use std::{cmp::Reverse, collections::BinaryHeap};

        let mut by_kind = HashMap::<u16, Vec<(usize, &Route)>>::new();
        for (side, plan) in plans.iter().enumerate() {
            for route in &plan.routes {
                let name = &plan.names.names[route.capture as usize];
                if capture_scope.is_some_and(|scope| !scope.contains(name.as_str())) {
                    continue;
                }
                for &kind in &route.kinds {
                    by_kind.entry(kind).or_default().push((side, route));
                }
            }
        }

        // Schedule one run per (kind, blob), skipping gaps without probing
        // every list for every blob. Keep absolute posting IDs for wide entries.
        let mut cursors = Vec::with_capacity(by_kind.len());
        let mut pending = BinaryHeap::with_capacity(by_kind.len());
        for (kind, routes) in by_kind {
            let Some(list) = self.lists.get(&kind) else { continue };
            let mut postings = list.iter().enumerate().map(move |(id, p)| {
                let (blob, width) = if p.blob == u16::MAX || p.width == u16::MAX {
                    self.wide[&(kind, id)]
                } else {
                    (u32::from(p.blob), u32::from(p.width))
                };
                (blob as usize, p, width)
            }).peekable();
            if let Some(&(first, _, _)) = postings.peek() {
                pending.push(Reverse((first, cursors.len())));
                cursors.push((routes, postings));
            }
        }

        for blob in 0..nblobs {
            let mut rows = [Vec::new(), Vec::new()];
            while let Some(&Reverse((next, slot))) = pending.peek() {
                if next != blob {
                    break;
                }
                pending.pop();
                let (routes, postings) = &mut cursors[slot];
                while let Some((_, p, width)) = postings.next_if(|&(id, _, _)| id == blob) {
                    for &(side, route) in routes.iter() {
                        if p.context & route.mask == route.context {
                            rows[side].push((route.capture, p.start, p.start + width));
                        }
                    }
                }
                if let Some(&(next, _, _)) = postings.peek() {
                    assert!(next > blob, "postings must be ordered by blob");
                    pending.push(Reverse((next, slot)));
                }
            }
            for row in &mut rows {
                row.sort_unstable();
                row.dedup();
            }
            let [before, after] = rows;
            visit(blob, before, after, &plans[0].names, &plans[1].names);
        }
        assert!(pending.is_empty(), "posting outside the indexed blob range");
    }

    // Count physical list entries traversed, before mask filtering.
    pub(super) fn visits(&self, plans: &[Option<Plan>;2], scope: Option<&BTreeSet<&str>>, fused: bool) -> usize {
        let mut seen = BTreeSet::new();
        let mut count = 0;
        for plan in plans.iter().flatten() {
            for route in &plan.routes {
                if scope.is_some_and(|s| !s.contains(plan.names.names[route.capture as usize].as_str())) { continue; }
                for kind in &route.kinds {
                    if !fused || seen.insert(*kind) {
                        count += self.lists.get(kind).map_or(0, Vec::len);
                    }
                }
            }
        }
        count
    }

    pub(super) fn endpoint(
        &self,
        plan: Plan,
        nblobs: usize,
        capture_scope: Option<&BTreeSet<&str>>,
    ) -> (Matches, CaptureNames) {
        let mut rows = vec![Vec::new(); nblobs];
        for route in plan.routes {
            if capture_scope.is_some_and(|scope| !scope.contains(plan.names.names[route.capture as usize].as_str())) {
                continue;
            }
            for kind in route.kinds {
                if let Some(postings) = self.lists.get(&kind) {
                    for (id, posting) in postings.iter().enumerate() {
                        if posting.context & route.mask != route.context {
                            continue;
                        }
                        let (blob, width) = if posting.blob == u16::MAX || posting.width == u16::MAX {
                            self.wide[&(kind, id)]
                        } else {
                            (u32::from(posting.blob), u32::from(posting.width))
                        };
                        rows[blob as usize].push((route.capture, posting.start, posting.start + width));
                    }
                }
            }
        }
        for row in &mut rows {
            row.sort_unstable();
            row.dedup();
        }
        (rows, plan.names)
    }
}


impl Index {
    /// Emit changed-route candidates unsupported by any common route for
    /// the same capture name. The caller still subtracts the two endpoints.
    /// Count one visit per consumed changed posting, plus each posting read
    /// during support lookup (including search comparisons and repeat reads).
    pub(super) fn probe_pair(
        &self,
        plans: [Plan; 2],
        nblobs: usize,
        capture_scope: Option<&BTreeSet<&str>>,
        mut visit: impl FnMut(usize, Vec<Capture>, Vec<Capture>, &CaptureNames, &CaptureNames),
    ) -> usize {
        use std::{cmp::Reverse, collections::BinaryHeap};

        fn decode(index: &Index, kind: u16, id: usize, p: Posting) -> (usize, u32) {
            if p.blob == u16::MAX || p.width == u16::MAX {
                let (blob, width) = index.wide[&(kind, id)];
                (blob as usize, width)
            } else {
                (usize::from(p.blob), u32::from(p.width))
            }
        }

        struct Support<'a> {
            kind: u16,
            list: &'a [Posting],
            tests: Vec<(u32, u32)>,
            pos: usize,
        }

        // Per side and capture ID, candidate keys increase by (blob, start).
        // Preorder postings can share a start with different widths. Keep
        // the lower bound at the first tie until the target key advances.
        impl Support<'_> {
            fn covers(
                &mut self,
                index: &Index,
                target: (usize, u32),
                width: u32,
                visits: &mut usize,
            ) -> bool {
                let mut read = |id: usize| {
                    *visits += 1;
                    let p = self.list[id];
                    let (blob, width) = decode(index, self.kind, id, p);
                    ((blob, p.start), width, p.context)
                };
                // Gallop from the previous lower bound before binary search,
                // so dense probes avoid searching the full remaining suffix.
                let mut lo = self.pos;
                let mut hi = lo;
                let mut step = 1usize;
                while hi < self.list.len() && read(hi).0 < target {
                    lo = hi + 1;
                    hi = lo.saturating_add(step).min(self.list.len());
                    step = step.saturating_mul(2);
                }
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if read(mid).0 < target {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                self.pos = lo;
                for id in lo..self.list.len() {
                    let (key, actual, context) = read(id);
                    if key != target {
                        break;
                    }
                    if actual == width && self.tests.iter().any(|&(m, c)| context & m == c) {
                        return true;
                    }
                }
                false
            }
        }

        // Expand wildcards first. Atom identity uses the string name because
        // the two independently compiled plans can assign different IDs.
        let mut atoms = BTreeMap::<(&str, u16, u32, u32), [Option<u32>; 2]>::new();
        for (side, plan) in plans.iter().enumerate() {
            for route in &plan.routes {
                let name = plan.names.names[route.capture as usize].as_str();
                if capture_scope.is_some_and(|scope| !scope.contains(name)) {
                    continue;
                }
                for &kind in &route.kinds {
                    let key = (name, kind, route.mask, route.context);
                    atoms.entry(key).or_default()[side] = Some(route.capture);
                }
            }
        }

        struct Changed {
            side: usize,
            capture: u32,
            mask: u32,
            context: u32,
        }
        let mut changed = HashMap::<u16, Vec<Changed>>::new();
        let mut common = plans.each_ref().map(|plan| {
            (0..plan.names.names.len()).map(|_| Vec::<Support<'_>>::new()).collect::<Vec<_>>()
        });
        for ((_, kind, mask, context), ids) in atoms {
            let Some(list) = self.lists.get(&kind) else { continue };
            if let [Some(left), Some(right)] = ids {
                for (side, capture) in [left, right].into_iter().enumerate() {
                    let groups = &mut common[side][capture as usize];
                    if groups.last().is_none_or(|group| group.kind != kind) {
                        groups.push(Support { kind, list, tests: Vec::new(), pos: 0 });
                    }
                    groups.last_mut().unwrap().tests.push((mask, context));
                }
            } else {
                for (side, capture) in ids.into_iter().enumerate() {
                    if let Some(capture) = capture {
                        changed.entry(kind).or_default().push(Changed { side, capture, mask, context });
                    }
                }
            }
        }

        // Share a single forward scan among all changed atoms of each kind.
        let mut cursors = Vec::with_capacity(changed.len());
        let mut pending = BinaryHeap::with_capacity(changed.len());
        for (kind, routes) in changed {
            let mut postings = self.lists[&kind].iter().enumerate().map(move |(id, &p)| {
                let (blob, width) = decode(self, kind, id, p);
                (blob, p, width)
            }).peekable();
            if let Some(&(first, _, _)) = postings.peek() {
                pending.push(Reverse((first, cursors.len())));
                cursors.push((routes, postings));
            }
        }

        let mut visits = 0usize;
        for blob in 0..nblobs {
            let mut rows = [Vec::new(), Vec::new()];
            while let Some(&Reverse((next, slot))) = pending.peek() {
                if next != blob {
                    break;
                }
                pending.pop();
                let (routes, postings) = &mut cursors[slot];
                while let Some((_, p, width)) = postings.next_if(|&(id, _, _)| id == blob) {
                    visits += 1;
                    for route in routes.iter() {
                        if p.context & route.mask == route.context {
                            rows[route.side].push((route.capture, p.start, p.start + width));
                        }
                    }
                }
                if let Some(&(next, _, _)) = postings.peek() {
                    assert!(next > blob, "postings must be ordered by blob");
                    pending.push(Reverse((next, slot)));
                }
            }
            for (side, row) in rows.iter_mut().enumerate() {
                row.sort_unstable();
                row.dedup();
                row.retain(|&(capture, start, end)| {
                    !common[side][capture as usize].iter_mut().any(|group| {
                        group.covers(self, (blob, start), end - start, &mut visits)
                    })
                });
            }
            let [before, after] = rows;
            visit(blob, before, after, &plans[0].names, &plans[1].names);
        }
        assert!(pending.is_empty(), "posting outside the indexed blob range");
        visits
    }
}


impl Index {
    // Control: any changed path hits. Keep duplicates and shared supports.
    pub(super) fn touch_pair(
        &self,
        plans: [Plan; 2],
        nblobs: usize,
        capture_scope: Option<&BTreeSet<&str>>,
        mut visit: impl FnMut(usize, Vec<Capture>, Vec<Capture>, &CaptureNames, &CaptureNames),
    ) -> usize {
        use std::{cmp::Reverse, collections::BinaryHeap};

        fn decode(index: &Index, kind: u16, id: usize, p: Posting) -> (usize, u32) {
            if p.blob == u16::MAX || p.width == u16::MAX {
                let (blob, width) = index.wide[&(kind, id)];
                (blob as usize, width)
            } else {
                (usize::from(p.blob), u32::from(p.width))
            }
        }

        struct Support<'a> {
            kind: u16,
            list: &'a [Posting],
            tests: Vec<(u32, u32)>,
            pos: usize,
        }

        // Per side and capture ID, candidate keys increase by (blob, start).
        // Preorder postings can share a start with different widths. Keep
        // the lower bound at the first tie until the target key advances.
        impl Support<'_> {
            fn covers(
                &mut self,
                index: &Index,
                target: (usize, u32),
                width: u32,
                visits: &mut usize,
            ) -> bool {
                let mut read = |id: usize| {
                    *visits += 1;
                    let p = self.list[id];
                    let (blob, width) = decode(index, self.kind, id, p);
                    ((blob, p.start), width, p.context)
                };
                // Gallop from the previous lower bound before binary search,
                // so dense probes avoid searching the full remaining suffix.
                let mut lo = self.pos;
                let mut hi = lo;
                let mut step = 1usize;
                while hi < self.list.len() && read(hi).0 < target {
                    lo = hi + 1;
                    hi = lo.saturating_add(step).min(self.list.len());
                    step = step.saturating_mul(2);
                }
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if read(mid).0 < target {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                self.pos = lo;
                for id in lo..self.list.len() {
                    let (key, actual, context) = read(id);
                    if key != target {
                        break;
                    }
                    if actual == width && self.tests.iter().any(|&(m, c)| context & m == c) {
                        return true;
                    }
                }
                false
            }
        }

        // Expand wildcards first. Atom identity uses the string name because
        // the two independently compiled plans can assign different IDs.
        let mut atoms = BTreeMap::<(&str, u16, u32, u32), [Option<u32>; 2]>::new();
        for (side, plan) in plans.iter().enumerate() {
            for route in &plan.routes {
                let name = plan.names.names[route.capture as usize].as_str();
                if capture_scope.is_some_and(|scope| !scope.contains(name)) {
                    continue;
                }
                for &kind in &route.kinds {
                    let key = (name, kind, route.mask, route.context);
                    atoms.entry(key).or_default()[side] = Some(route.capture);
                }
            }
        }

        struct Changed {
            side: usize,
            capture: u32,
            mask: u32,
            context: u32,
        }
        let mut changed = HashMap::<u16, Vec<Changed>>::new();
        let mut common = plans.each_ref().map(|plan| {
            (0..plan.names.names.len()).map(|_| Vec::<Support<'_>>::new()).collect::<Vec<_>>()
        });
        for ((_, kind, mask, context), ids) in atoms {
            let Some(list) = self.lists.get(&kind) else { continue };
            if let [Some(left), Some(right)] = ids {
                for (side, capture) in [left, right].into_iter().enumerate() {
                    let groups = &mut common[side][capture as usize];
                    if groups.last().is_none_or(|group| group.kind != kind) {
                        groups.push(Support { kind, list, tests: Vec::new(), pos: 0 });
                    }
                    groups.last_mut().unwrap().tests.push((mask, context));
                }
            } else {
                for (side, capture) in ids.into_iter().enumerate() {
                    if let Some(capture) = capture {
                        changed.entry(kind).or_default().push(Changed { side, capture, mask, context });
                    }
                }
            }
        }

        // Share a single forward scan among all changed atoms of each kind.
        let mut cursors = Vec::with_capacity(changed.len());
        let mut pending = BinaryHeap::with_capacity(changed.len());
        for (kind, routes) in changed {
            let mut postings = self.lists[&kind].iter().enumerate().map(move |(id, &p)| {
                let (blob, width) = decode(self, kind, id, p);
                (blob, p, width)
            }).peekable();
            if let Some(&(first, _, _)) = postings.peek() {
                pending.push(Reverse((first, cursors.len())));
                cursors.push((routes, postings));
            }
        }

        let mut visits = 0usize;
        for blob in 0..nblobs {
            let mut rows = [Vec::new(), Vec::new()];
            while let Some(&Reverse((next, slot))) = pending.peek() {
                if next != blob {
                    break;
                }
                pending.pop();
                let (routes, postings) = &mut cursors[slot];
                while let Some((_, p, width)) = postings.next_if(|&(id, _, _)| id == blob) {
                    visits += 1;
                    for route in routes.iter() {
                        if p.context & route.mask == route.context {
                            rows[route.side].push((route.capture, p.start, p.start + width));
                        }
                    }
                }
                if let Some(&(next, _, _)) = postings.peek() {
                    assert!(next > blob, "postings must be ordered by blob");
                    pending.push(Reverse((next, slot)));
                }
            }
            let [before, after] = rows;
            visit(blob, before, after, &plans[0].names, &plans[1].names);
        }
        assert!(pending.is_empty(), "posting outside the indexed blob range");
        visits
    }
}

impl Index {
    // Symmetric difference of path descriptions. The bitmaps retain only
    // the incoming edge. Dropping the far test over-approximates a path.
    pub(super) fn file_hits(&self, plans:[Plan;2], n:usize,
        scope:Option<&BTreeSet<&str>>) -> Vec<usize> {
        assert!(self.file_only);
        let mut atoms=HashMap::new();
        for (i,p) in plans.iter().enumerate() {
            for r in &p.routes {
                let name=p.names.names[r.capture as usize].as_str();
                if scope.is_some_and(|s| !s.contains(name)){continue;}
                for &k in &r.kinds {
                    *atoms.entry((name,k,r.mask,r.context)).or_insert(0u8)|=1<<i;
                }
            }
        }
        let mut ans=vec![0u64;n.div_ceil(64)];
        for ((_,k,m,c),sides) in atoms {
            if sides==3 {continue;}
            for (&(kind,e),bits) in &self.bitmap {
                if kind==k && (e & m as u16)==c as u16 {
                    for (dst,x) in ans.iter_mut().zip(bits) {*dst |= *x;}
                }
            }
        }
        (0..n).filter(|&i| ans[i/64]&(1u64<<(i%64))!=0).collect()
    }
}
