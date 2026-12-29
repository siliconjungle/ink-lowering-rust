//! Native applications invoke typed actions. Keep the state, journal and
//! restore operations in the application crate. Pure functions can be compiled
//! independently on a unit receiver, so they never gain access to live state.
use crate::state_native::TableStorage;
use ink_core::{
    core::CheckedModule,
    planning::CheckedPlan,
    syntax::{Expr, Program, Type},
    LangResult,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const HEADER: &str = "#![allow(non_camel_case_types,non_snake_case,unused_variables,unused_parens,unused_imports,unused_braces,unused_mut,dead_code)]\n";

/// Generated source only. Deserializing an emission confers no validation.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Library {
    pub name: String,
    pub dependencies: Vec<String>,
    pub source: String,
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Project {
    pub source: String,
    pub libraries: Vec<Library>,
}

#[derive(Default)]
struct Methods {
    declarations: String,
    bodies: String,
}

pub(crate) struct Output {
    pub values: String,
    pub wire: BTreeSet<String>,
    pub debug: BTreeSet<String>,
    methods: Vec<Methods>,
}

impl Output {
    pub fn method(&mut self, index: usize, inline: &str, signature: &str, body: &str) {
        let methods = &mut self.methods[index];
        writeln!(methods.declarations, "{signature};").unwrap();
        writeln!(methods.bodies, "{inline}{signature}{{{body}}}").unwrap();
    }
}

// Only types reachable from a host call, state row or event need a wire codec.
fn reachable<'a>(p: &'a Program, roots: impl IntoIterator<Item = &'a Type>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut pending: Vec<_> = roots.into_iter().collect();
    while let Some(t) = pending.pop() {
        match t {
            Type::Named(n) if names.insert(n.clone()) => {
                if let Some(fields) = p.records.get(n) {
                    pending.extend(fields.iter().map(|(_, t)| t));
                }
            }
            Type::Vector(t, _) | Type::List(t) | Type::Buffer(t) | Type::Option(t) => {
                pending.push(t)
            }
            Type::Result(k, v) | Type::Table(k, v) | Type::Map(k, v) => {
                pending.push(k);
                pending.push(v);
            }
            _ => {}
        }
    }
    names
}

// A parameter-loan plan leaves all collection storage and operation
// sites unchanged. Match the entire plan so new capabilities fail closed.
pub(crate) fn read_loans_only(selected: &ink_core::physical::Plan) -> LangResult<bool> {
    let loans: ink_core::physical::Plan = serde_json::from_value(serde_json::json!({
        "schema":selected.schema,"semantics":selected.semantics,
        "input_core_sha256":selected.input_core_sha256,
        "borrow_reads":selected.borrow_reads
    })).map_err(|e| e.to_string())?;
    Ok(serde_json::to_value(selected).map_err(|e| e.to_string())?
        == serde_json::to_value(loans).map_err(|e| e.to_string())?)
}

/// Emit a statically linked application. Only unmodified source and checked
/// parameter loans are supported. No dynamic dispatch or Wasm ABI is exported.
pub fn project(
    module: &CheckedModule,
    plan: Option<&CheckedPlan>,
    shared_records: &BTreeSet<String>,
) -> LangResult<Project> {
    let p = module.program();
    let physical = if let Some(plan) = plan {
        if plan.original().identity()? != module.identity()?
            || plan.module().identity()? != module.identity()?
            || plan.protocol().is_some()
            || plan.maintained().is_some()
            || plan.relations().is_some()
        {
            return Err("native application needs a source-preserving parameter plan".into());
        }
        let physical = plan.physical().ok_or("expected physical parameter plan")?;
        if !read_loans_only(physical.plan())? {
            return Err("native application supports only checked read loans".into());
        }
        Some(physical)
    } else {
        None
    };
    let debug = reachable(p, p.events.values());
    let mut wire = reachable(
        p,
        p.states
            .iter()
            .map(|s| &s.ty)
            .chain(p.actions.iter().flat_map(|a| {
                a.params
                    .iter()
                    .map(|(_, t)| t)
                    .chain(std::iter::once(&a.result))
            })),
    );
    wire.extend(debug.iter().cloned());
    for n in shared_records {
        if !p.records.contains_key(n)
            || ink_core::local_collections::owned(&Type::Named(n.clone()), p)
        {
            return Err(format!(
                "expected an immutable record for native sharing: {n}"
            ));
        }
    }
    let _records = sharing::enter(shared_records);
    let mut output = Output {
        values: String::new(),
        wire,
        debug,
        methods: (0..p.functions.len()).map(|_| Methods::default()).collect(),
    };
    let layout = crate::snapshot::layout(p)?;
    let state = crate::state_native::native_source(
        module,
        &layout,
        TableStorage::Ordered,
        physical,
        &mut output,
    )?;
    Ok(assemble(p, output, state))
}

pub(crate) mod sharing {
    use super::*;
    use std::cell::RefCell;
    thread_local! {
        static RECORDS:RefCell<BTreeSet<String>>=const{RefCell::new(BTreeSet::new())};
    }
    pub struct Scope(BTreeSet<String>);
    impl Drop for Scope {
        fn drop(&mut self) {
            RECORDS.with(|r| *r.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    pub fn enter(names: &BTreeSet<String>) -> Scope {
        Scope(RECORDS.with(|r| r.replace(names.clone())))
    }
    pub fn shared(name: &str) -> bool {
        RECORDS.with(|r| r.borrow().contains(name))
    }
    pub fn fields(name: &str) -> String {
        if shared(name) {
            format!("InkFields_{name}")
        } else {
            crate::state_native::ident(name)
        }
    }
    pub fn literal(name: &str, fields: String) -> String {
        if shared(name) {
            format!("InkShared::new(InkFields_{name}{{{fields}}})")
        } else {
            format!("l_{name}{{{fields}}}")
        }
    }
    // A final projection can only transfer a field if none of its enclosing
    // records live behind a shared handle.
    pub fn through_shared<'a>(
        p: &'a Program,
        mut t: &'a Type,
        fields: impl IntoIterator<Item = &'a str>,
    ) -> bool {
        RECORDS.with(|r| {
            let names = r.borrow();
            if names.is_empty() {
                return false;
            }
            for field in fields {
                let Type::Named(n) = t else { break };
                if names.contains(n) {
                    return true;
                }
                let Some((_, next)) = p
                    .records
                    .get(n)
                    .and_then(|fs| fs.iter().find(|(f, _)| f == field))
                else {
                    break;
                };
                t = next;
            }
            false
        })
    }
}

// Two iterative DFS passes group cycles without recursive graph traversal.
// Emit callees before callers when the edges describe function calls.
pub(crate) fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut reverse = vec![Vec::new(); edges.len()];
    for (i, es) in edges.iter().enumerate() {
        for &j in es {
            reverse[j].push(i);
        }
    }
    let mut seen = vec![false; edges.len()];
    let mut order = Vec::with_capacity(edges.len());
    for root in 0..edges.len() {
        if seen[root] {
            continue;
        }
        let mut stack = vec![(root, false)];
        while let Some((i, done)) = stack.pop() {
            if done {
                order.push(i);
                continue;
            }
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            stack.push((i, true));
            stack.extend(edges[i].iter().rev().map(|&j| (j, false)));
        }
    }
    seen.fill(false);
    let mut groups = Vec::new();
    for root in order.into_iter().rev() {
        if seen[root] {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            group.push(i);
            stack.extend(&reverse[i]);
        }
        groups.push(group);
    }
    groups.reverse();
    groups
}

fn assemble(p: &Program, mut output: Output, state: String) -> Project {
    let index: BTreeMap<_, _> = p
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let edges: Vec<_> = p
        .functions
        .iter()
        .map(|f| {
            let mut calls = BTreeSet::new();
            ink_core::analysis::walk(&f.body, |e| {
                if let Expr::Call(n, _) = e {
                    if let Some(&i) = index.get(n.as_str()) {
                        calls.insert(i);
                    }
                }
            });
            calls.into_iter().collect::<Vec<_>>()
        })
        .collect();
    let mut batches = Vec::new();
    let mut batch = Vec::new();
    let mut bytes = 0;
    let mut assigned = vec![0; edges.len()];
    // The budgets control compilation granularity only. An indivisible recursive
    // component gets its own crate even if it exceeds the preferred batch size.
    for group in components(&edges) {
        let n: usize = group.iter().map(|&i| output.methods[i].bodies.len()).sum();
        if !batch.is_empty() && (batch.len() + group.len() > 1100 || bytes + n > 3_400_000) {
            batches.push(std::mem::take(&mut batch));
            bytes = 0;
        }
        for &i in &group {
            assigned[i] = batches.len();
        }
        bytes += n;
        batch.extend(group);
    }
    if !batch.is_empty() {
        batches.push(batch);
    }
    let mut libraries=vec![Library{
        name:"inkdata".into(),dependencies:vec![],
        source:format!("{HEADER}{}\npub struct InkFunctions;\npub mod imports {{pub use num_bigint::BigInt;pub use serde_json::{{Value as Json,json}};pub use std::collections::BTreeMap;}}\n",output.values),
    }];
    let mut source = format!("{HEADER}pub use inkdata::*;\nuse inkdata::imports::*;\n");
    for (k, indices) in batches.into_iter().enumerate() {
        let deps: BTreeSet<_> = indices
            .iter()
            .flat_map(|&i| edges[i].iter().map(|&j| assigned[j]))
            .filter(|&d| d != k)
            .collect();
        let name = format!("inkbatch{k}");
        let mut dependencies = vec!["inkdata".into()];
        let mut code = format!("{HEADER}use inkdata::*;\nuse inkdata::imports::*;\n");
        for d in deps {
            debug_assert!(d < k);
            writeln!(code, "use inkbatch{d}::Methods{d};").unwrap();
            dependencies.push(format!("inkbatch{d}"));
        }
        writeln!(code, "pub trait Methods{k} {{").unwrap();
        for &i in &indices {
            code.push_str(&output.methods[i].declarations);
        }
        writeln!(code, "}}\nimpl Methods{k} for InkFunctions {{").unwrap();
        for i in indices {
            code.push_str(&std::mem::take(&mut output.methods[i]).bodies);
        }
        code.push_str("}\n");
        writeln!(source, "use {name}::Methods{k};").unwrap();
        libraries.push(Library {
            name,
            dependencies,
            source: code,
        });
    }
    source.push_str(&state);
    source.push_str("\nimpl std::ops::Deref for State {type Target=InkFunctions;fn deref(&self)->&InkFunctions{&InkFunctions}}\n");
    Project { source, libraries }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_projection_is_immutable_and_scoped_to_the_requested_project() {
        let module=CheckedModule::from_source(ink_core::syntax::parse(r#"
            module frame;
            record Cell { words:List<u32>, }
            record Index { cell:Cell, }
            record Wrap { index:Index, }
            fn read(w:Wrap)->List<u32>{return w.index.cell.words;}
            fn sample(xs:List<Index>,d:Index)->Cell{return xs.at_or(1,d).cell;}
            fn pack(x:u32)->Index{return Index{cell:Cell{words:[x]}};}
            state Store:Table<u32,Index>=Table.empty();
            change put(x:u32)->Result<Unit,String> writes(Store){Store.put(0,pack(x));return Ok(());}
        "#).unwrap()).unwrap();
        let project_a = project(&module, None, &BTreeSet::from(["Index".into()])).unwrap();
        assert!(project_a.libraries[0]
            .source
            .contains("pub type l_Index=InkShared<InkFields_Index>"));
        let methods = &project_a.libraries[1].source;
        assert!(methods.contains("InkShared::new(InkFields_Index"));
        let restore = project_a
            .source
            .split_once("fn restore_with_limits(")
            .unwrap()
            .1;
        assert!(restore.contains("InkShared::new(InkFields_Index{"));
        assert!(!restore.contains("l_Index{l_cell:"));
        assert!(
            methods.contains("l_words).clone()") || methods.contains("l_words.clone()"),
            "{methods}"
        );
        assert!(!project_a.source.contains("call_json("));
        assert!(project_a.source.contains("fn invoke_l_put("));
        assert!(project(&module, None, &BTreeSet::from(["Unknown".into()])).is_err());
        let ordinary = project(&module, None, &BTreeSet::new()).unwrap();
        assert!(ordinary.libraries[0].source.contains("pub struct l_Index{"));
        assert!(!ordinary.libraries[1].source.contains("InkShared::new("));
    }

    #[test]
    fn recursion_stays_local_and_dependencies_come_first() {
        let edges = vec![vec![1, 3], vec![2], vec![1], vec![2], vec![]];
        let got = components(&edges);
        let owner = |i| got.iter().position(|group| group.contains(&i)).unwrap();
        assert_eq!(got.len(), 4);
        assert_eq!(owner(1), owner(2));
        assert!(owner(1) < owner(3) && owner(3) < owner(0));
    }
}
