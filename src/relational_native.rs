//! Literal private indexes for source-bound checked scalar projections/word joins.
//! No source pattern, cost inference or public mutable value enters this lane.
use crate::{
    maintained_native::{input, Emit, Value},
    state_native::{ident, ty},
};
use ink_core::{
    core::CheckedModule,
    logic::{Declaration, Sort},
    maintained_relations::{CheckedRelations, Site},
    syntax::Type,
    LangResult,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};
pub(crate) struct Relation {
    pub table: String,
    pub payload: String,
}
pub(crate) struct Join {
    pub name: String,
    pub site: Site,
    pub left: usize,
    pub right: usize,
}
pub(crate) struct Code {
    pub declarations: String,
    pub methods: String,
    pub projections: Vec<Relation>,
    pub joins: Vec<Join>,
}
fn tuple(
    sort: &Sort,
    ds: &BTreeMap<String, Declaration>,
    place: &str,
) -> LangResult<(String, Value)> {
    let Sort::Data(id) = sort else {
        return Err("relational record carrier".into());
    };
    let Some(Declaration::Datatype { constructors }) = ds.get(id) else {
        return Err("relational record declaration".into());
    };
    let mut ts = vec![];
    let mut values = vec![];
    for (i, t) in constructors[0].fields.iter().enumerate() {
        let p = format!("({place}).{i}");
        match t {
            Sort::U64 => {
                ts.push("u64");
                values.push(Value::Word(p));
            }
            Sort::Bool => {
                ts.push("bool");
                values.push(Value::Bool(p));
            }
            _ => return Err("relational record field carrier".into()),
        }
    }
    Ok((format!("({},)", ts.join(",")), Value::Fields(0, values)))
}
fn emit(
    ds: &BTreeMap<String, Declaration>,
    id: &str,
    args: Vec<Value>,
    record: bool,
) -> LangResult<String> {
    let Some(Declaration::Function { params, body, .. }) = ds.get(id) else {
        return Err("relational callback".into());
    };
    if params.len() != args.len() {
        return Err("relational callback arity".into());
    }
    let env = params.iter().map(|(n, _)| n.clone()).zip(args).collect();
    let mut emitter = Emit {
        ds,
        active: BTreeSet::from([id.into()]),
        next: 0,
        work: 0,
    };
    let mut code = String::new();
    let value = emitter.expr(body, &env, &mut code, 0)?;
    let result = if record {
        let Value::Fields(0, fields) = value else {
            return Err("relational projection constructor".into());
        };
        format!(
            "({},)",
            fields
                .iter()
                .map(Value::scalar)
                .collect::<LangResult<Vec<_>>>()?
                .join(",")
        )
    } else {
        value.scalar()?
    };
    if code.len() > 262144 {
        return Err("relational callback source bound".into());
    }
    Ok(format!("{code}{result}"))
}
pub(crate) fn lower(module: &CheckedModule, checked: &CheckedRelations) -> LangResult<Code> {
    checked.require_module(module)?;
    let p = module.program();
    let model = ink_core::action_model::Projection::derive(module)?;
    let ds = checked.definition().reachable_executable_declarations()?;
    let mut declarations = String::from("struct RelationCache{\n");
    let mut methods = String::new();
    let mut projections = vec![];
    let mut joins = vec![];
    for (i, n) in checked.package().projections.iter().enumerate() {
        let state = p
            .states
            .iter()
            .find(|s| s.name == n.table)
            .ok_or("relational root")?;
        let Type::Table(_, row) = &state.ty else {
            return Err("relational root carrier".into());
        };
        let (payload, projected) = tuple(&checked.payloads()[i], &ds, "(*row)")?;
        let key = Value::Word("key".into());
        let raw = input(p, &model, row, "(*row)", 0)?;
        writeln!(
            methods,
            "fn relation_{i}_project(key:u64,row:&{})->{payload}{{{}}}",
            ty(row)?,
            emit(&ds, &n.project, vec![key.clone(), raw], true)?
        )
        .unwrap();
        for (name, id, result) in [("active", &n.active, "bool"), ("group", &n.group, "u64")] {
            writeln!(
                methods,
                "fn relation_{i}_{name}(key:u64,row:&{payload})->{result}{{{}}}",
                emit(&ds, id, vec![key.clone(), projected.clone()], false)?
            )
            .unwrap();
        }
        writeln!(declarations,"p_{i}:std::collections::BTreeMap<u64,std::collections::BTreeMap<u64,{payload}>>,k_{i}:std::collections::BTreeMap<u64,u64>,").unwrap();
        projections.push(Relation {
            table: n.table.clone(),
            payload,
        });
    }
    let count = checked.package().joins.len();
    writeln!(
        declarations,
        "totals:[u64;{count}],\n}}\nimpl RelationCache{{fn new()->Self{{Self{{totals:[0;{count}],"
    )
    .unwrap();
    for i in 0..projections.len() {
        writeln!(
            declarations,
            "p_{i}:std::collections::BTreeMap::new(),k_{i}:std::collections::BTreeMap::new(),"
        )
        .unwrap();
    }
    declarations.push_str("}}}\n");
    for (i, j) in checked.package().joins.iter().enumerate() {
        let (_, left) = tuple(&checked.payloads()[j.left], &ds, "(*left)")?;
        let (_, right) = tuple(&checked.payloads()[j.right], &ds, "(*right)")?;
        writeln!(
            methods,
            "fn relation_pair_{i}(left_key:u64,left:&{},right_key:u64,right:&{})->u64{{{}}}",
            projections[j.left].payload,
            projections[j.right].payload,
            emit(
                &ds,
                &j.pair,
                vec![
                    Value::Word("left_key".into()),
                    left,
                    Value::Word("right_key".into()),
                    right
                ],
                false
            )?
        )
        .unwrap();
        joins.push(Join {
            name: j.name.clone(),
            site: j.site.clone(),
            left: j.left,
            right: j.right,
        });
    }
    // Build lazily from validated private source rows. Publish after construction.
    methods.push_str("fn ensure_relations(&mut self){if self.relations.is_some(){return;}let mut c=RelationCache::new();");
    for (i, n) in projections.iter().enumerate() {
        writeln!(methods,"for(key,row)in self.{}.iter(){{let value=Self::relation_{i}_project(*key,row);if Self::relation_{i}_active(*key,&value){{let group=Self::relation_{i}_group(*key,&value);c.k_{i}.insert(*key,group);c.p_{i}.entry(group).or_default().insert(*key,value);}}}}",ident(&n.table)).unwrap();
    }
    for (i, j) in joins.iter().enumerate() {
        let l = j.left;
        let r = j.right;
        writeln!(methods,"for(group,lefts)in &c.p_{l}{{if let Some(rights)=c.p_{r}.get(group){{for(lk,left)in lefts{{for(rk,right)in rights{{c.totals[{i}]=c.totals[{i}].wrapping_add(Self::relation_pair_{i}(*lk,left,*rk,right));}}}}}}}}").unwrap();
    }
    methods.push_str("if self.host.is_some()||self.relation_action{self.undo.push(Undo::RelationsInit);}self.relations=Some(c);}\n");
    for (i, n) in projections.iter().enumerate() {
        let payload = &n.payload;
        writeln!(methods,"fn relation_{i}_restore(c:&mut RelationCache,key:u64,old:Option<(u64,{payload})>){{if let Some(group)=c.k_{i}.remove(&key){{if let Some(bucket)=c.p_{i}.get_mut(&group){{bucket.remove(&key);if bucket.is_empty(){{c.p_{i}.remove(&group);}}}}}}if let Some((group,value))=old{{c.k_{i}.insert(key,group);c.p_{i}.entry(group).or_default().insert(key,value);}}}}").unwrap();
        writeln!(methods,"fn relation_{i}_update(&mut self,key:u64,new:Option<(u64,{payload})>){{let Some(c)=self.relations.as_mut()else{{return;}};let old=c.k_{i}.get(&key).and_then(|group|c.p_{i}.get(group).and_then(|b|b.get(&key)).map(|value|(*group,*value)));let prior=c.totals;").unwrap();
        for (j, edge) in joins.iter().enumerate() {
            let other = if edge.left == i {
                edge.right
            } else if edge.right == i {
                edge.left
            } else {
                continue;
            };
            let pair = if edge.left == i {
                format!("Self::relation_pair_{j}(key,&value,*other_key,other)")
            } else {
                format!("Self::relation_pair_{j}(*other_key,other,key,&value)")
            };
            writeln!(methods,"for(before,item)in [(true,old),(false,new)]{{if let Some((group,value))=item{{if let Some(bucket)=c.p_{other}.get(&group){{for(other_key,other)in bucket{{let pair={pair};c.totals[{j}]=if before{{c.totals[{j}].wrapping_sub(pair)}}else{{c.totals[{j}].wrapping_add(pair)}};}}}}}}}}").unwrap();
        }
        writeln!(methods,"Self::relation_{i}_restore(c,key,new);self.undo.push(Undo::Relation{i}(key,old,prior));}}").unwrap();
    }
    if declarations.len() + methods.len() > 1_000_000 {
        return Err("relational controller source bound".into());
    }
    Ok(Code {
        declarations,
        methods,
        projections,
        joins,
    })
}
impl Code {
    pub fn before_write(&self, table: &str) -> String {
        let mut out = String::new();
        for (i, _) in self
            .projections
            .iter()
            .enumerate()
            .filter(|(_, p)| p.table == table)
        {
            writeln!(out,"if self.relations.is_some(){{let projected=value.as_ref().map(|row|Self::relation_{i}_project(key,row)).and_then(|row|if Self::relation_{i}_active(key,&row){{Some((Self::relation_{i}_group(key,&row),row))}}else{{None}});self.relation_{i}_update(key,projected);}}").unwrap();
        }
        out
    }
}
