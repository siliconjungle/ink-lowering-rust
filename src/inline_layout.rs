//! An inline record field needs a Box exactly when it closes a cycle.
//! A list, table or map already supplies indirection. The source schema's
//! recursion graph includes these edges, so it cannot decide native layout.
use crate::syntax::{Program, Type};
use std::collections::{BTreeSet, HashMap};

fn inline_names(t: &Type, visit: &mut impl FnMut(&str) -> bool) -> bool {
    match t {
        Type::Named(n) => visit(n),
        Type::Option(inner) | Type::Vector(inner, _) => inline_names(inner, visit),
        Type::Result(ok, err) => inline_names(ok, visit) || inline_names(err, visit),
        _ => false,
    }
}

/// A single projection or separately compiled body may only touch one type.
/// Walk its reachable record definitions on demand, with no recursion through
/// record declarations, and without copying their names into the visited set.
pub(crate) fn boxed_field<'p>(owner: &str, t: &Type, p: &'p Program) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = Vec::new();
    let mut inspect = |t: &Type, pending: &mut Vec<&'p [(String, Type)]>| {
        inline_names(t, &mut |name| {
            if name == owner {
                return true;
            }
            if let Some((name, fields)) = p.records.get_key_value(name) {
                if seen.insert(name.as_str()) {
                    pending.push(fields);
                }
            }
            false
        })
    };
    if inspect(t, &mut pending) {
        return true;
    }
    while let Some(fields) = pending.pop() {
        if fields.iter().any(|(_, t)| inspect(t, &mut pending)) {
            return true;
        }
    }
    false
}

pub(crate) struct Layout<'a> {
    groups: HashMap<&'a str, usize>,
}

impl<'a> Layout<'a> {
    pub(crate) fn for_module(program: &'a Program) -> Self {
        // Nothing to index until one field stores a named type inline.
        if !program
            .records
            .values()
            .flatten()
            .any(|(_, t)| inline_names(t, &mut |_| true))
        {
            return Self {
                groups: HashMap::new(),
            };
        }
        let records: Vec<_> = program.records.keys().map(String::as_str).collect();
        let ids: HashMap<_, _> = records
            .iter()
            .enumerate()
            .map(|(i, &name)| (name, i))
            .collect();
        let mut edges = vec![Vec::new(); records.len()];
        for (fields, outgoing) in program.records.values().zip(&mut edges) {
            for (_, t) in fields {
                inline_names(t, &mut |name| {
                    if let Some(&id) = ids.get(name) {
                        outgoing.push(id);
                    }
                    false
                });
            }
        }
        let mut groups = HashMap::new();
        for component in crate::native_app::components(&edges) {
            let id = component[0];
            if component.len() > 1 || edges[id].contains(&id) {
                for node in component {
                    groups.insert(records[node], id);
                }
            }
        }
        Self { groups }
    }

    /// The field is declared on `owner`, so the forward edge already exists.
    /// A path back exists exactly for names in the same cyclic component.
    pub(crate) fn boxed(&self, owner: &str, field: &Type) -> bool {
        !self.groups.is_empty()
            && self.groups.get(owner).is_some_and(|id| {
                inline_names(field, &mut |name| self.groups.get(name) == Some(id))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(name: &str) -> Type {
        Type::Named(name.to_owned())
    }

    fn list(t: Type) -> Type {
        Type::List(Box::new(t))
    }

    #[test]
    fn primitive_fields_and_indirect_cycles_need_no_index() {
        let mut p = Program::default();
        p.records.insert(
            "Tree".into(),
            vec![
                ("value".into(), Type::U32),
                ("children".into(), list(named("Tree"))),
            ],
        );
        let layout = Layout::for_module(&p);
        assert!(layout.groups.is_empty());
        for (_, field) in &p.records["Tree"] {
            assert!(!layout.boxed("Tree", field));
            assert!(!boxed_field("Tree", field, &p));
        }
    }

    #[test]
    fn only_inline_edges_in_the_same_cycle_are_boxed() {
        let mut p = Program::default();
        p.records
            .insert("Outer".into(), vec![("link".into(), named("A"))]);
        p.records.insert(
            "A".into(),
            vec![
                (
                    "via_result".into(),
                    Type::Result(Box::new(named("Leaf")), Box::new(named("B"))),
                ),
                ("self_link".into(), Type::Option(Box::new(named("A")))),
                ("items".into(), list(named("B"))),
                ("leaf".into(), named("Leaf")),
            ],
        );
        p.records.insert(
            "B".into(),
            vec![("via_vector".into(), Type::Vector(Box::new(named("A")), 2))],
        );
        p.records
            .insert("Leaf".into(), vec![("indirect".into(), list(named("A")))]);
        let fields = Layout::for_module(&p);
        for (owner, members) in &p.records {
            for (name, t) in members {
                let expected = matches!(name.as_str(), "via_result" | "via_vector" | "self_link");
                assert_eq!(fields.boxed(owner, t), expected, "{owner}.{name}");
                assert_eq!(boxed_field(owner, t, &p), expected, "{owner}.{name}");
            }
        }
        p.records.get_mut("B").unwrap()[0].1 = list(named("A"));
        let changed = Layout::for_module(&p);
        assert!(!changed.boxed("A", &p.records["A"][0].1));
    }

    #[test]
    fn all_small_directed_graphs_agree_with_individual_field_queries() {
        // Every three-record directed graph, including isolated records,
        // self loops, several components and one-way links between cycles.
        let names = ["A", "B", "C"];
        for mask in 0..512u32 {
            let mut p = Program::default();
            for (i, owner) in names.iter().enumerate() {
                let fields = names
                    .iter()
                    .enumerate()
                    .map(|(j, target)| {
                        let edge = if mask & (1 << (i * 3 + j)) != 0 {
                            Type::Option(Box::new(named(target)))
                        } else {
                            list(named(target))
                        };
                        (format!("field{j}"), edge)
                    })
                    .collect();
                p.records.insert((*owner).into(), fields);
            }
            let all = Layout::for_module(&p);
            for (owner, fields) in &p.records {
                for (key, t) in fields {
                    assert_eq!(
                        all.boxed(owner, t),
                        boxed_field(owner, t, &p),
                        "{mask} {owner}.{key}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_long_record_chain_does_not_recurse_on_the_compiler_stack() {
        let mut p = Program::default();
        for i in 0..8192 {
            p.records.insert(
                format!("N{i}"),
                vec![("next".into(), Type::Named(format!("N{}", i + 1)))],
            );
        }
        p.records
            .insert("N8192".into(), vec![("last".into(), Type::Bool)]);
        let acyclic = Layout::for_module(&p);
        assert!(!acyclic.boxed("N0", &p.records["N0"][0].1));
        assert!(!boxed_field("N0", &p.records["N0"][0].1, &p));
        p.records.get_mut("N8192").unwrap()[0].1 = named("N2048");
        let cyclic = Layout::for_module(&p);
        for i in [0, 2047, 2048, 5000, 8192] {
            let name = format!("N{i}");
            let field = &p.records[&name][0].1;
            assert_eq!(cyclic.boxed(&name, field), i >= 2048);
            assert_eq!(boxed_field(&name, field, &p), i >= 2048);
        }
    }
}
