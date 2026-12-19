use std::{cell::Cell, collections::HashMap, rc::Rc};

use tree_sitter::Node;

pub type Range = (usize, usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Anchor,
    Loop,
    Outside,
}

impl Rule {
    fn mask(self) -> u8 {
        match self {
            Self::Anchor => 0b11,
            Self::Loop => 0b10,
            Self::Outside => 0b01,
        }
    }

    fn selected(mask: u8) -> Option<Self> {
        match mask {
            0b01 => Some(Self::Outside),
            0b10 => Some(Self::Loop),
            0b11 => Some(Self::Anchor),
            _ => None,
        }
    }

    fn accepts(self, state: usize) -> bool {
        self.mask() & (1 << usize::from(state == 3)) != 0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind {
    For,
    Block,
    Statement,
    Other,
}

impl From<Node<'_>> for Kind {
    fn from(node: Node<'_>) -> Self {
        match node.kind() {
            "for_statement" => Self::For,
            "block" => Self::Block,
            "expression_statement" => Self::Statement,
            _ => Self::Other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Edge {
    id: usize,
    offset: usize,
    body: bool,
}

#[derive(Debug, PartialEq, Eq, Hash)]
struct Shape {
    kind: Kind,
    width: Option<usize>,
    children: Box<[Edge]>,
}

struct Entry {
    shape: Rc<Shape>,
    support: [Cell<Option<bool>>; 8],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Occurrence {
    id: usize,
    start: usize,
}

struct ImportNode<'tree> {
    syntax: Node<'tree>,
    emits: bool,
    children: Vec<usize>,
}

#[derive(Default)]
pub struct Dag {
    entries: Vec<Entry>,
    ids: HashMap<Rc<Shape>, usize>,
    fuse_equal: bool,
}

fn note<'tree>(
    syntax: Node<'tree>,
    emits: bool,
    nodes: &mut Vec<ImportNode<'tree>>,
    by_syntax: &mut HashMap<Node<'tree>, usize>,
) -> usize {
    if let Some(&index) = by_syntax.get(&syntax) {
        nodes[index].emits |= emits;
        return index;
    }
    let index = nodes.len();
    nodes.push(ImportNode {
        syntax,
        emits,
        children: Vec::new(),
    });
    by_syntax.insert(syntax, index);
    if let Some(parent) = syntax.parent() {
        let parent = note(parent, false, nodes, by_syntax);
        nodes[parent].children.push(index);
    }
    index
}

impl Dag {
    pub fn new(fuse_equal: bool) -> Self {
        Self {
            fuse_equal,
            ..Self::default()
        }
    }

    pub fn import<'tree>(
        &mut self,
        root: Node<'tree>,
        hits: impl IntoIterator<Item = Node<'tree>>,
    ) -> Option<Occurrence> {
        let mut nodes = Vec::new();
        let mut by_syntax = HashMap::new();
        for hit in hits {
            note(hit, true, &mut nodes, &mut by_syntax);
        }
        let root_index = *by_syntax.get(&root)?;
        Some(Occurrence {
            id: self.intern(root_index, &nodes),
            start: root.start_byte(),
        })
    }

    fn intern(&mut self, at: usize, nodes: &[ImportNode<'_>]) -> usize {
        let node = &nodes[at];
        let start = node.syntax.start_byte();
        let body = node.syntax.child_by_field_name("body");
        let mut children: Vec<_> = node
            .children
            .iter()
            .map(|&index| {
                let syntax = nodes[index].syntax;
                let id = self.intern(index, nodes);
                Edge {
                    id,
                    offset: syntax.start_byte() - start,
                    body: Some(syntax) == body,
                }
            })
            .collect();
        children.sort_by_key(|edge| edge.offset);
        let shape = Shape {
            kind: node.syntax.into(),
            width: node.emits.then(|| node.syntax.end_byte() - start),
            children: children.into_boxed_slice(),
        };
        if let Some(&id) = self.ids.get(&shape) {
            return id;
        }
        let id = self.entries.len();
        let shape = Rc::new(shape);
        self.ids.insert(shape.clone(), id);
        self.entries.push(Entry {
            shape,
            support: Default::default(),
        });
        id
    }

    fn shape(&self, node: Occurrence) -> &Shape {
        &self.entries[node.id].shape
    }

    fn step(&self, parent: Kind, state: usize, edge: Edge) -> usize {
        let child = self.entries[edge.id].shape.kind;
        match (parent, state, child) {
            (Kind::For, _, Kind::Block) if edge.body => 1,
            (Kind::Block, 1, Kind::Statement) => 2,
            (Kind::Statement, 2, _) => 3,
            _ => 0,
        }
    }

    fn supported(&self, id: usize, state: usize, rule: Rule) -> bool {
        if rule == Rule::Anchor {
            return true;
        }
        let entry = &self.entries[id];
        let slot = state + if rule == Rule::Outside { 4 } else { 0 };
        if let Some(value) = entry.support[slot].get() {
            return value;
        }
        let shape = &entry.shape;
        let value = (rule.accepts(state) && shape.width.is_some())
            || shape
                .children
                .iter()
                .any(|&edge| self.supported(edge.id, self.step(shape.kind, state, edge), rule));
        entry.support[slot].set(Some(value));
        value
    }

    pub fn statistics(&self) -> (usize, usize, usize) {
        let edges = self
            .entries
            .iter()
            .map(|entry| entry.shape.children.len())
            .sum();
        let summaries = self
            .entries
            .iter()
            .map(|entry| {
                entry
                    .support
                    .iter()
                    .filter(|state| state.get().is_some())
                    .count()
            })
            .sum();
        (self.entries.len(), edges, summaries)
    }

    pub fn delta(
        &self,
        old: Option<Occurrence>,
        new: Option<Occurrence>,
        from: Rule,
        to: Rule,
    ) -> Changes {
        let mut changes = Changes::default();
        self.compare(old, new, 0, 0, from, to, &mut changes);
        changes.added.sort_unstable();
        changes.removed.sort_unstable();
        changes.added.dedup();
        changes.removed.dedup();
        diff_ranges(&changes.removed, &changes.added)
    }

    fn compare(
        &self,
        old: Option<Occurrence>,
        new: Option<Occurrence>,
        old_state: usize,
        new_state: usize,
        from: Rule,
        to: Rule,
        changes: &mut Changes,
    ) {
        if old == new && old_state == new_state {
            if from == to {
                return;
            }
            if self.fuse_equal {
                if let Some(root) = old {
                    if let Some(rule) = Rule::selected(from.mask() & !to.mask()) {
                        self.enumerate(root, old_state, rule, &mut changes.removed);
                    }
                    if let Some(rule) = Rule::selected(to.mask() & !from.mask()) {
                        self.enumerate(root, old_state, rule, &mut changes.added);
                    }
                }
                return;
            }
        }
        let old = old.filter(|node| self.supported(node.id, old_state, from));
        let new = new.filter(|node| self.supported(node.id, new_state, to));
        if old.is_none() && new.is_none() {
            return;
        }
        let old_range = old.and_then(|node| self.site(node, old_state, from));
        let new_range = new.and_then(|node| self.site(node, new_state, to));
        if old_range != new_range {
            changes.removed.extend(old_range);
            changes.added.extend(new_range);
        }

        let before = old.map_or(&[][..], |node| &self.shape(node).children);
        let after = new.map_or(&[][..], |node| &self.shape(node).children);
        let old_child = |edge: Edge| {
            old.map(|node| {
                (
                    Occurrence {
                        id: edge.id,
                        start: node.start + edge.offset,
                    },
                    self.step(self.shape(node).kind, old_state, edge),
                )
            })
        };
        let new_child = |edge: Edge| {
            new.map(|node| {
                (
                    Occurrence {
                        id: edge.id,
                        start: node.start + edge.offset,
                    },
                    self.step(self.shape(node).kind, new_state, edge),
                )
            })
        };
        let mut visit = |a: Option<Edge>, b: Option<Edge>| {
            let a = a.and_then(old_child);
            let b = b.and_then(new_child);
            self.compare(
                a.map(|x| x.0),
                b.map(|x| x.0),
                a.map_or(0, |x| x.1),
                b.map_or(0, |x| x.1),
                from,
                to,
                changes,
            );
        };
        // Equal projections in the prefix or suffix remain paired even after a byte shift.
        let same = |a: &Edge, b: &Edge| a.id == b.id && a.body == b.body;
        let prefix = before
            .iter()
            .zip(after)
            .take_while(|(a, b)| same(a, b))
            .count();
        let suffix = before[prefix..]
            .iter()
            .rev()
            .zip(after[prefix..].iter().rev())
            .take_while(|(a, b)| same(a, b))
            .count();
        for (&a, &b) in before[..prefix].iter().zip(&after[..prefix]) {
            visit(Some(a), Some(b));
        }
        let mid_before = &before[prefix..before.len() - suffix];
        let mid_after = &after[prefix..after.len() - suffix];
        for i in 0..mid_before.len().max(mid_after.len()) {
            visit(mid_before.get(i).copied(), mid_after.get(i).copied());
        }
        for (&a, &b) in before[before.len() - suffix..]
            .iter()
            .zip(&after[after.len() - suffix..])
        {
            visit(Some(a), Some(b));
        }
    }

    fn site(&self, node: Occurrence, state: usize, rule: Rule) -> Option<Range> {
        if rule.accepts(state) {
            self.shape(node)
                .width
                .map(|width| (node.start, node.start + width))
        } else {
            None
        }
    }

    fn enumerate(&self, node: Occurrence, state: usize, rule: Rule, out: &mut Vec<Range>) {
        if !self.supported(node.id, state, rule) {
            return;
        }
        out.extend(self.site(node, state, rule));
        let shape = self.shape(node);
        for &edge in &shape.children {
            let child = Occurrence {
                id: edge.id,
                start: node.start + edge.offset,
            };
            self.enumerate(child, self.step(shape.kind, state, edge), rule, out);
        }
    }
}

#[derive(Default)]
pub struct Changes {
    pub added: Vec<Range>,
    pub removed: Vec<Range>,
}

pub fn diff_ranges(old: &[Range], new: &[Range]) -> Changes {
    let mut changes = Changes::default();
    let (mut a, mut b) = (0, 0);
    while a < old.len() && b < new.len() {
        match old[a].cmp(&new[b]) {
            std::cmp::Ordering::Less => {
                changes.removed.push(old[a]);
                a += 1;
            }
            std::cmp::Ordering::Greater => {
                changes.added.push(new[b]);
                b += 1;
            }
            std::cmp::Ordering::Equal => {
                a += 1;
                b += 1;
            }
        }
    }
    changes.removed.extend_from_slice(&old[a..]);
    changes.added.extend_from_slice(&new[b..]);
    changes
}
