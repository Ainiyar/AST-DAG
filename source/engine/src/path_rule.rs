use std::collections::HashMap;

use tree_sitter::Language;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label {
    pub parent: u16,
    pub field: u16,
    pub child: u16,
}

pub struct Rule {
    pub name: String,
    pub negated: bool,
    pub ancestor: Option<u16>,
    edges: Vec<Label>,
}

impl Label {
    pub fn matches(self, event: Self) -> bool {
        self.parent == event.parent
            && self.child == event.child
            && (self.field == 0 || self.field == event.field)
    }
}

fn tokens(source: &str) -> Vec<&str> {
    let mut result = Vec::new();
    let mut offset = 0;
    while offset < source.len() {
        let tail = &source[offset..];
        let first = tail.chars().next().unwrap();
        if first.is_whitespace() {
            offset += first.len_utf8();
            continue;
        }
        if first == ';' {
            offset += tail.find('\n').unwrap_or(tail.len());
            continue;
        }
        let end = match tail.as_bytes()[0] {
            b'(' | b')' | b':' => 1,
            b'"' => tail[1..].find('"').expect("closing quote") + 2,
            _ => tail
                .find(|ch: char| ch.is_whitespace() || matches!(ch, '(' | ')' | ':'))
                .unwrap_or(tail.len()),
        };
        result.push(&tail[..end]);
        offset += end;
    }
    result
}

struct Parser<'s> {
    remaining: &'s [&'s str],
    language: &'s Language,
}

impl<'s> Parser<'s> {
    fn take(&mut self) -> &'s str {
        let (first, rest) = self.remaining.split_first().expect("query token");
        self.remaining = rest;
        first
    }

    fn expect(&mut self, token: &str) {
        assert_eq!(self.take(), token, "linear named-child query fragment");
    }

    fn pattern(&mut self, edges: &mut Vec<Label>) -> u16 {
        self.expect("(");
        let name = self.take();
        let parent = self.language.id_for_node_kind(name, true);
        assert_ne!(parent, 0, "unknown Java node kind {name}");
        if name == "method_invocation" {
            for token in ["name", ":", "(", "identifier", ")", "@name", ")", "@hit"] {
                self.expect(token);
            }
        } else {
            let field = if self.remaining.first() == Some(&"(") {
                0
            } else {
                let name = self.take();
                self.expect(":");
                self.language
                    .field_id_for_name(name.as_bytes())
                    .expect("Java field")
                    .get()
            };
            let where_to = edges.len();
            edges.push(Label {
                parent,
                field,
                child: 0,
            });
            edges[where_to].child = self.pattern(edges);
            self.expect(")");
        }
        parent
    }
}

impl Rule {
    pub fn parse(source: &str, language: &Language) -> Self {
        let tokens = tokens(source);
        let mut parser = Parser {
            remaining: &tokens,
            language,
        };
        let mut edges = Vec::new();
        parser.expect("(");
        parser.pattern(&mut edges);
        for token in ["(", "#eq?", "@name"] {
            parser.expect(token);
        }
        let name = parser
            .take()
            .strip_prefix('"')
            .and_then(|x| x.strip_suffix('"'))
            .expect("literal anchor name");
        assert!(
            !name.contains('\\'),
            "escaped names are outside the linear query fragment"
        );
        parser.expect(")");
        parser.expect(")");
        assert!(
            parser.remaining.is_empty(),
            "a single linear query is required"
        );
        assert!(edges.len() < u64::BITS as usize);
        let directive = source
            .lines()
            .next()
            .and_then(|line| line.trim().strip_prefix("; astdag: "));
        let (ancestor, negated) = match directive.and_then(|value| value.split_once(' ')) {
            Some((relation @ ("inside" | "outside"), kind)) => {
                assert!(
                    edges.is_empty(),
                    "a strict ancestor guard takes a bare anchor"
                );
                let id = language.id_for_node_kind(kind, true);
                assert_ne!(id, 0, "unknown Java ancestor kind {kind}");
                (Some(id), relation == "outside")
            }
            _ => (None, directive == Some("complement")),
        };
        Self {
            name: name.into(),
            negated,
            ancestor,
            edges,
        }
    }

    pub fn compile(&self, names: &HashMap<String, u32>, labels: &[Label]) -> Selector {
        Selector::new(
            names.get(&self.name).copied(),
            self.edges.clone(),
            self.negated,
            self.ancestor,
            labels,
        )
    }
}

#[derive(Clone)]
pub struct Selector {
    pub name: Option<u32>,
    pub edges: Vec<Label>,
    pub negated: bool,
    pub ancestor: Option<u16>,
    transition: Vec<u64>,
    required: u64,
}

impl Selector {
    pub fn adjacent(site: u16, edges: Vec<Label>, labels: &[Label]) -> Self {
        Self::new(Some(u32::from(site)), edges, false, None, labels)
    }

    fn new(
        name: Option<u32>,
        edges: Vec<Label>,
        negated: bool,
        ancestor: Option<u16>,
        labels: &[Label],
    ) -> Self {
        let transition = if edges.is_empty() && ancestor.is_none() {
            Vec::new()
        } else {
            labels
                .iter()
                .map(|event| {
                    if let Some(ancestor) = ancestor {
                        return u64::from(event.parent == ancestor);
                    }
                    edges.iter().enumerate().fold(0, |mask, (i, target)| {
                        if target.matches(*event) {
                            mask | (1 << i)
                        } else {
                            mask
                        }
                    })
                })
                .collect()
        };
        let required = if ancestor.is_some() {
            1
        } else {
            edges.len().checked_sub(1).map_or(0, |bit| 1 << bit)
        };
        Self {
            name,
            edges,
            negated,
            ancestor,
            transition,
            required,
        }
    }

    pub fn empty(labels: usize) -> Self {
        Self {
            name: None,
            edges: Vec::new(),
            negated: false,
            ancestor: None,
            transition: vec![0; labels],
            required: 0,
        }
    }

    pub fn step(&self, state: u64, edge: u32) -> u64 {
        if self.ancestor.is_some() {
            return state | self.mask(edge);
        }
        ((state << 1) | 1) & self.mask(edge)
    }

    pub fn mask(&self, edge: u32) -> u64 {
        if self.transition.is_empty() {
            0
        } else {
            self.transition[edge as usize]
        }
    }

    pub fn accepts(&self, state: u64) -> bool {
        (self.required == 0 || state & self.required != 0) != self.negated
    }

    pub fn same_rule(&self, other: &Self) -> bool {
        self.name == other.name
            && self.edges == other.edges
            && self.negated == other.negated
            && self.ancestor == other.ancestor
    }
}
