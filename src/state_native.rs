//! Typed Rust lowering for the checked stateful subset. Generated programs do
//! not depend on this crate and do not carry an AST or expression evaluator.
use crate::ownership::{self, Uses};
use crate::native_app::{Output as NativeOutput, sharing};
use crate::{syntax::*, LangResult};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(crate) fn ident(s: &str) -> String {
    format!("l_{s}")
}
pub(crate) fn ty(t: &Type) -> LangResult<String> {
    Ok(match t {
        Type::I32 => "i32".into(),
        Type::F32 => "f32".into(),
        Type::F64 => "f64".into(),
        Type::Vector(t, n) => format!("[{};{}]", ty(t)?, n),
        Type::U64 => "u64".into(),
        Type::U32 => "u32".into(),
        Type::Int => "BigInt".into(),
        Type::Unit => "()".into(),
        Type::String => "String".into(),
        Type::Bool => "bool".into(),
        Type::Named(n) if n == "ArithmeticError" => "InkArithmeticError".into(),
        Type::Named(n) => ident(n),
        Type::List(a) => crate::columns::names(a).map(|n|n.0).unwrap_or(format!("Vec<{}>", ty(a)?)),
        Type::Buffer(a) => crate::columns::names(a).map(|n|n.1).unwrap_or(format!("OwnedBuffer<{}>", ty(a)?)),
        Type::Map(k, v) => format!("OwnedMap<{},{}>", ty(k)?, ty(v)?),
        Type::Option(a) => format!("Option<{}>", ty(a)?),
        Type::Result(a, b) => format!("Result<{},{}>", ty(a)?, ty(b)?),
        Type::Table(a, b) => format!("InkTable<{},{}>", ty(a)?, ty(b)?),
        Type::Unknown => {
            return Err("native state backend needs a resolved type; add an annotation".into())
        }
    })
}
// Box only record fields whose inline representation reaches the enclosing
// record again. Ink types and JSON shapes remain unchanged.
pub(crate) fn boxed_field(owner: &str, t: &Type, p: &Program) -> bool {
    fn reaches(owner: &str, t: &Type, p: &Program, seen: &mut BTreeSet<String>) -> bool {
        match t {
            Type::Named(n) if n == owner => true,
            Type::Named(n) if seen.insert(n.clone()) => p
                .records
                .get(n)
                .is_some_and(|fs| fs.iter().any(|(_, t)| reaches(owner, t, p, seen))),
            Type::Option(t) | Type::Vector(t, _) => reaches(owner, t, p, seen),
            Type::Result(a, b) => reaches(owner, a, p, seen) || reaches(owner, b, p, seen),
            _ => false, // Vec and BTreeMap already provide indirection.
        }
    }
    reaches(owner, t, p, &mut BTreeSet::new())
}
fn field_ty(owner: &str, t: &Type, p: &Program) -> LangResult<String> {
    let tname = ty(t)?;
    Ok(if boxed_field(owner, t, p) {
        format!("Box<{tname}>")
    } else {
        tname
    })
}
type Env = BTreeMap<String, Type>;
pub(crate) fn word_expression(name: &str, args: &[String]) -> String {
    match name {
        "word_widen_u32_to_u64" => format!("u64::from({})", args[0]),
        "word_narrow_u64_to_u32" => format!("({}) as u32", args[0]),
        "word_not" => format!("!({})", args[0]),
        "word_and" | "word_or" | "word_xor" => format!(
            "(({}) {} ({}))",
            args[0],
            match name {
                "word_and" => "&",
                "word_or" => "|",
                _ => "^",
            },
            args[1]
        ),
        _ => format!("({}).{name}({})", args[0], args[1]),
    }
}
struct Emitter<'a> {
    p: &'a Program,
    execution: &'a ink_core::action_ir::Execution,
    physical: Option<&'a ink_core::physical::CheckedPhysicalPlan>,
    serial: usize,
    /// Lexical ownership state for the action body being emitted.
    uses: Uses,
    binders: BTreeMap<String, usize>,
    /// >0 while an expression is emitted only to learn its type.
    probe: usize,
    /// Locals currently holding a shared borrow of a table row.
    borrowed: BTreeSet<String>,
    /// Field snapshots taken when a borrowed row had to be released.
    aliases: BTreeMap<(String, String), String>,
    /// Set by an aggregate for its immediate list argument: a map/filter stage
    /// may then return an iterator instead of a collected vector.
    lazy: bool,
    /// Reports that the stage honoured `lazy`.
    lazy_done: bool,
}

struct StoredArgument<'e> {
    root: &'e str,
    key: &'e Expr,
    default: &'e Expr,
    key_type: Type,
    row_type: Type,
    value_type: Type,
    fields: Vec<(&'e str, bool)>,
}

/// Retained derived values: immutable keeps and parameterless scalar queries keep
/// their last result until a table they can observe is written. Reads are
/// deterministic functions of the tables, so a retained value is the value a
/// fresh evaluation would produce. Rollback and restore discard every result.
struct Retained {
    /// (cache field, roots it observes)
    caches: Vec<(String, BTreeSet<String>)>,
    keeps: BTreeSet<String>,
    queries: BTreeSet<String>,
}
fn retainable(t: &Type) -> bool {
    matches!(t, Type::U32 | Type::U64 | Type::I32 | Type::F32 | Type::F64 | Type::Bool | Type::Unit | Type::Int)
}
fn retained(p: &Program, effects: &ink_core::effects::CheckedEffects) -> LangResult<Retained> {
    let mut r = Retained { caches: vec![], keeps: BTreeSet::new(), queries: BTreeSet::new() };
    for k in &p.keeps {
        if !ink_core::local_collections::owned(&k.ty, p) {
            r.caches.push((format!("retained_keep_{}", ident(&k.name)), effects.keep(&k.name).ok_or("missing checked keep effects")?.access.reads.clone()));
            r.keeps.insert(k.name.clone());
        }
    }
    for a in &p.actions {
        if a.kind == ActionKind::Query && a.params.is_empty() && a.emits.is_empty() && retainable(&a.result) && !p.contracts.precondition_checks.contains_key(&a.name) {
            r.caches.push((format!("retained_query_{}", ident(&a.name)), effects.action(&a.name).ok_or("missing checked query effects")?.access.reads.clone()));
            r.queries.insert(a.name.clone());
        }
    }
    Ok(r)
}
/// Conservative range analysis for one exact sum of an unsigned row field.
/// Full key-domain cardinality is used, not an observed size or host RAM bound.

impl Emitter<'_> {
    fn movable(&self, n: &str) -> bool {
        self.binders.get(n) == Some(&1) && !self.borrowed.contains(n)
    }
    /// Records one emitted read of local `n`; true when it is the final read
    /// of the whole local, so the generated code may move it.
    fn read(&mut self, n: &str) -> bool {
        if self.probe > 0 {
            return false;
        }
        if let Some(left) = self.uses.whole.get_mut(n) {
            *left = left.saturating_sub(1);
        }
        let Some(left) = self.uses.var.get_mut(n) else {
            return false;
        };
        *left = left.saturating_sub(1);
        *left == 0 && self.movable(n)
    }
    /// Disjoint fields can finish independently. A later whole-record read,
    /// shadowed binding, callback capture or stored-row loan retains copying.
    fn read_field(&mut self, n: &str, field: &str) -> bool {
        if self.probe > 0 {
            return false;
        }
        if let Some(left) = self.uses.var.get_mut(n) {
            *left = left.saturating_sub(1);
        }
        let Some(left) = self.uses.field.get_mut(&(n.to_owned(), field.to_owned())) else {
            return false;
        };
        *left = left.saturating_sub(1);
        *left == 0 && self.uses.whole.get(n).copied().unwrap_or(0) == 0 && self.movable(n)
    }
    fn reset_ownership(&mut self, params: &[(String, Type)], body: &[Statement]) {
        self.uses = Uses::of_block(self.p, body);
        self.binders = ownership::binders(params, body);
        self.probe = 0;
        self.borrowed.clear();
        self.aliases.clear();
    }
    fn clear_ownership(&mut self) {
        self.uses = Uses::default();
        self.binders.clear();
        self.borrowed.clear();
        self.aliases.clear();
    }
    fn fresh(&mut self) -> String {
        self.serial += 1;
        format!("tmp_{}", self.serial)
    }

    // A value-state read is lowered by core to a table lookup with an eager
    // default. The stored value, or a field of it, can be borrowed for a
    // single observation without cloning the containing record.
    fn stored_argument<'e>(&self, mut expr: &'e Expr, env: &Env) -> Option<StoredArgument<'e>> {
        let mut fields = Vec::new();
        while let Expr::Field(base, field) = expr {
            fields.push(field.as_str());
            expr = base;
        }
        let Expr::Method(lookup, unwrap, defaults) = expr else { return None };
        let ("unwrap_or", [default]) = (unwrap.as_str(), defaults.as_slice()) else { return None };
        let Expr::Method(root, get, keys) = lookup.as_ref() else { return None };
        let (Expr::Var(name), "get", [key]) = (root.as_ref(), get.as_str(), keys.as_slice()) else { return None };
        if env.contains_key(name) || ownership::expr_mutates_state(self.p, default) {
            return None;
        }
        let state = self.p.states.iter().find(|state| state.name == *name)?;
        let Type::Table(key_type, row_type) = &state.ty else { return None };
        let mut value_type = row_type.as_ref();
        let mut projections = Vec::with_capacity(fields.len());
        for field in fields.into_iter().rev() {
            let Type::Named(owner) = value_type else { return None };
            let (_, field_type) = self.p.records.get(owner)?.iter().find(|(name, _)| name == field)?;
            projections.push((field, boxed_field(owner, field_type, self.p)));
            value_type = field_type;
        }
        Some(StoredArgument {
            root: name,
            key,
            default,
            key_type: key_type.as_ref().clone(),
            row_type: row_type.as_ref().clone(),
            value_type: value_type.clone(),
            fields: projections,
        })
    }

    fn stored_projection(&mut self, arg: &StoredArgument<'_>, env: &Env, bindings: &mut String)
        -> LangResult<String>
    {
        let key = self.expr(arg.key, env, Some(&arg.key_type))?.0;
        let key_value = self.fresh();
        let slot = self.fresh();
        let fallback = self.fresh();
        let default = self.expr(arg.default, env, Some(&arg.row_type))?.0;
        let row = self.fresh();
        let rt = ty(&arg.row_type)?;
        writeln!(bindings, "let {key_value}={key};let {slot}=self.{}.get(&{key_value});", ident(arg.root)).unwrap();
        write!(bindings, "let {fallback}:{rt}={default};let {row}={slot}.unwrap_or(&{fallback});").unwrap();
        let mut place = format!("(*{row})");
        for &(field, boxed) in &arg.fields {
            place = format!("{place}.{}", ident(field));
            if boxed {
                place = format!("(*{place})");
            }
        }
        Ok(place)
    }

    fn expr(&mut self, e: &Expr, env: &Env, want: Option<&Type>) -> LangResult<(String, Type)> {
        let lazy = std::mem::take(&mut self.lazy);
        let resolved = self.execution.type_of(e).cloned();
        let want = want.or(resolved.as_ref());
        use Type as T;
        let (code, t) = match e {
            Expr::Float(bits) => (format!("f32::from_bits({bits}u32)"), T::F32),
            Expr::Double(bits) => (format!("f64::from_bits({bits}u64)"), T::F64),
            Expr::Neg(value) => {
                if want == Some(&T::I32) && matches!(value.as_ref(), Expr::Num(2147483648)) {
                    return Ok(("i32::MIN".into(), T::I32));
                }
                let (v, t) = self.expr(value, env, want)?;
                let code = if t == T::F32 {
                    format!("f32::from_bits(({v}).to_bits()^0x80000000)")
                } else if t == T::F64 {
                    format!("f64::from_bits(({v}).to_bits()^0x8000000000000000)")
                } else if t == T::Int {
                    format!("-({v})")
                } else {
                    format!("({v}).wrapping_neg()")
                };
                (code, t)
            }
            Expr::Let(n, annotation, value, body) => {
                let (value, t) = self.expr(value, env, annotation.as_deref())?;
                let mut local = env.clone();
                local.insert(n.clone(), t.clone());
                let (body, result) = self.expr(body, &local, want)?;
                (
                    format!("{{let {}:{}={value};{body}}}", ident(n), ty(&t)?),
                    result,
                )
            }
            Expr::Num(n) => {
                let t = want
                    .filter(|t| matches!(t, T::U32 | T::Int | T::I32 | T::F32 | T::F64))
                    .cloned()
                    .unwrap_or(T::U64);
                let s = match t {
                    T::Int => format!("BigInt::from({n}u64)"),
                    T::U32 => format!("{n}u32"),
                    T::I32 => format!("{n}i32"),
                    T::F32 => format!("f32::from_bits({}u32)", (*n as f32).to_bits()),
                    T::F64 => format!("f64::from_bits({}u64)", (*n as f64).to_bits()),
                    _ => format!("{n}u64"),
                };
                (s, t)
            }
            Expr::Bool(v) => (v.to_string(), T::Bool),
            Expr::String(v) => (format!("{:?}.to_owned()", v), T::String),
            Expr::Unit => ("()".into(), T::Unit),
            Expr::Var(n) => {
                if let Some(t) = env.get(n) {
                    if self.read(n) {
                        // Final read of an owned local: move instead of clone.
                        (ident(n), t.clone())
                    } else {
                        (
                            format!("<{} as Clone>::clone(&{})", ty(t)?, ident(n)),
                            t.clone(),
                        )
                    }
                } else if n == "None" {
                    (
                        "None".into(),
                        want.cloned().unwrap_or(T::Option(Box::new(T::Unknown))),
                    )
                } else if let Some(k) = self.p.keeps.iter().find(|k| &k.name == n) {
                    (format!("self.keep_{}()", ident(n)), k.ty.clone())
                } else {
                    return Err(format!("native: unsupported variable {n}"));
                }
            }
            Expr::Field(base, f) => {
                if let Expr::Var(n) = &**base {
                    if self.p.enums.contains_key(n) {
                        return Ok((format!("{}::{}", ident(n), ident(f)), T::Named(n.clone())));
                    }
                    if let Some(alias) = self.aliases.get(&(n.clone(), f.clone())).cloned() {
                        return self.expr(&Expr::Var(alias), env, want);
                    }
                    // Avoid copying an entire record just to access one field.
                    if let Some(T::Named(n)) = env.get(n) {
                        if let Some(fields) = self.p.records.get(n) {
                            if let Some((_, t)) = fields.iter().find(|(s, _)| s == f) {
                                if let Expr::Var(v) = &**base {
                                    // The final read of an owned record may move
                                    // the field out (a partial move).
                                    let code = if self.read_field(v, f) && !sharing::shared(n) {
                                        format!("{}.{}", ident(v), ident(f))
                                    } else {
                                        format!("{}.{}.clone()", ident(v), ident(f))
                                    };
                                    return Ok((code, t.clone()));
                                }
                            }
                        }
                    }
                }
                if let Some(arg) = self.stored_argument(e, env) {
                    let mut bindings = String::new();
                    let place = self.stored_projection(&arg, env, &mut bindings)?;
                    return Ok((format!("{{{bindings}{place}.clone()}}"), arg.value_type));
                }
                let (b, t) = self.expr(base, env, None)?;
                if let T::Vector(t, _) = t {
                    let i = ["x", "y", "z", "w"]
                        .iter()
                        .position(|s| *s == f)
                        .ok_or("vector component")?;
                    return Ok((format!("({b})[{i}].clone()"), *t));
                }
                let T::Named(n) = t else {
                    return Err("native field requires record".into());
                };
                let t = self
                    .p
                    .records
                    .get(&n)
                    .and_then(|fs| fs.iter().find(|(s, _)| s == f))
                    .ok_or("native: unknown field")?
                    .1
                    .clone();
                (
                    if boxed_field(&n, &t, self.p) {
                        format!("(*({b}).{}).clone()", ident(f))
                    } else {
                        format!("({b}).{}.clone()", ident(f))
                    },
                    t,
                )
            }
            Expr::Record(n, fs) => {
                let mut fields = vec![];
                for (f, e) in fs {
                    let t = &self.p.records[n].iter().find(|(x, _)| x == f).unwrap().1;
                    let (s, _) = self.expr(e, env, Some(t))?;
                    fields.push(format!(
                        "{}:{}",
                        ident(f),
                        if boxed_field(n, t, self.p) {
                            format!("Box::new({s})")
                        } else {
                            s
                        }
                    ))
                }
                (
                    sharing::literal(n, fields.join(",")),
                    T::Named(n.clone()),
                )
            }
            Expr::Try(e) => {
                let (s, t) = self.expr(e, env, None)?;
                let T::Result(a, _) = t else {
                    return Err("native: ? requires Result".into());
                };
                (format!("({s})?"), *a)
            }
            Expr::Binary(op, a, b) => {
                let (mut ac, mut at) = self.expr(a, env, None)?;
                if matches!(&**a, Expr::Num(_)) {
                    self.probe += 1;
                    let probed = self.expr(b, env, None);
                    self.probe -= 1;
                    let (_, bt) = probed?;
                    if matches!(bt, T::U32 | T::Int | T::I32 | T::F32 | T::F64) {
                        (ac, at) = self.expr(a, env, Some(&bt))?
                    }
                }
                let (bc, _) = self.expr(b, env, Some(&at))?;
                let arithmetic = ["+", "-", "*"].contains(&op.as_str());
                let s = if (op == "==" || op == "!=") && !matches!(at,T::F32|T::F64) {
                    format!(
                        "{}InkDataEq::ink_data_eq(&({ac}),&({bc}))",
                        if op == "!=" { "!" } else { "" }
                    )
                } else if arithmetic && matches!(at, T::U32 | T::U64 | T::I32) {
                    let method = match op.as_str() {
                        "+" => "wrapping_add",
                        "-" => "wrapping_sub",
                        _ => "wrapping_mul",
                    };
                    format!("({ac}).{method}({bc})")
                } else if arithmetic && at == T::F32 {
                    format!("temporary::ink_f32(({}) {op} ({}))",crate::primitive_emit::uncanonical(&ac),crate::primitive_emit::uncanonical(&bc))
                } else if arithmetic && at == T::F64 {
                    format!("temporary::ink_f64(({}) {op} ({}))",crate::primitive_emit::uncanonical(&ac),crate::primitive_emit::uncanonical(&bc))
                } else {
                    format!("(({ac}) {op} ({bc}))")
                };
                (s, if arithmetic { at } else { T::Bool })
            }
            Expr::Call(n, args) => match n.as_str() {
                n if ink_core::primitives::primitive(n) => {
                    let first=args.first().and_then(|a|self.execution.type_of(a));
                    let (params,result)=ink_core::primitives::signature(n,first)?;
                    let values=args.iter().zip(params).map(|(a,t)|self.expr(a,env,Some(&t)).map(|x|x.0)).collect::<LangResult<Vec<_>>>()?;
                    (crate::primitive_emit::expression(n,&values,first)?,result)
                }
                name if ink_core::word::primitive(name) => {
                    let t = want
                        .cloned()
                        .or_else(|| self.execution.type_of(e).cloned())
                        .ok_or("resolved word type")?;
                    let ts = ink_core::word::arguments(name, &t);
                    let args = args
                        .iter()
                        .zip(ts)
                        .map(|(a, t)| self.expr(a, env, Some(&t)).map(|x| x.0))
                        .collect::<LangResult<Vec<_>>>()?;
                    (word_expression(name, &args), t)
                }
                "choose" => {
                    let (c, _) = self.expr(&args[0], env, Some(&T::Bool))?;
                    let (a, t) = self.expr(&args[1], env, resolved.as_ref().or(want))?;
                    let (b, _) = self.expr(&args[2], env, Some(&t))?;
                    (format!("if {c} {{{a}}} else {{{b}}}"), t)
                }
                "list" => {
                    let t = resolved.as_ref().or(want).ok_or("list type")?;
                    let T::List(inner) = t else {
                        return Err("list type".into());
                    };
                    let values = args
                        .iter()
                        .map(|e| self.expr(e, env, Some(inner)).map(|(s, _)| s))
                        .collect::<LangResult<Vec<_>>>()?;
                    (format!("vec![{}]{}",values.join(","),if crate::columns::names(inner).is_some(){".into()"}else{""}),t.clone())
                }
                "vec2" | "vec3" | "vec4" => {
                    let t = resolved.as_ref().or(want).ok_or("vector type")?;
                    let code = args
                        .iter()
                        .map(|e| self.expr(e, env, None).map(|(s, _)| s))
                        .collect::<LangResult<Vec<_>>>()?;
                    (format!("[{}]", code.join(",")), t.clone())
                }
                "Ok" | "Err" | "Some" => {
                    let inner = match (n.as_str(), want) {
                        ("Ok", Some(T::Result(a, _)))
                        | ("Err", Some(T::Result(_, a)))
                        | ("Some", Some(T::Option(a))) => Some(&**a),
                        _ => None,
                    };
                    let (s, t) = self.expr(&args[0], env, inner)?;
                    let out = want.cloned().unwrap_or_else(|| match n.as_str() {
                        "Ok" => T::Result(Box::new(t), Box::new(T::Unknown)),
                        "Err" => T::Result(Box::new(T::Unknown), Box::new(t)),
                        _ => T::Option(Box::new(t)),
                    });
                    (format!("{n}({s})"), out)
                }
                "Int" => {
                    let (s, _) = self.expr(&args[0], env, None)?;
                    (format!("BigInt::from({s})"), T::Int)
                }
                "checked_add" | "checked_sub" | "checked_mul" => {
                    let context = match want {
                        Some(T::Result(t, _)) => Some(t.as_ref()),
                        _ => None,
                    };
                    let (a, t) = self.expr(&args[0], env, context)?;
                    let (b, _) = self.expr(&args[1], env, Some(&t))?;
                    (
                        format!("({a}).{n}({b}).ok_or(InkArithmeticError::Overflow)"),
                        T::Result(Box::new(t), Box::new(T::Named("ArithmeticError".into()))),
                    )
                }
                "sum" | "count" => {
                    self.lazy = self.probe == 0;
                    let emitted = self.expr(&args[0], env, None);
                    self.lazy = false;
                    let streamed = std::mem::take(&mut self.lazy_done);
                    let (s, t) = emitted?;
                    let T::List(t) = t else {
                        return Err("native aggregate requires list".into());
                    };
                    let s = if streamed { s } else { format!("({s}).into_iter()") };
                    if n == "count" {
                        (format!("BigInt::from(({s}).count())"), T::Int)
                    } else {
                        let zero = if *t == T::Int {
                            "BigInt::from(0u8)".into()
                        } else {
                            format!("0{}", ty(&t)?)
                        };
                        let add = if *t == T::F32 {
                            "temporary::ink_f32_carried(a+b)"
                        } else if *t == T::F64 {
                            "temporary::ink_f64_carried(a+b)"
                        } else if *t == T::Int {
                            "a+b"
                        } else {
                            "a.wrapping_add(b)"
                        };
                        (format!("({s}).fold({zero},|a,b|{add})"), *t)
                    }
                }
                _ => {
                    let function = self.p.functions.iter().find(|f| &f.name == n);
                    let (params, result, is_change, prefix) =
                        if let Some(a) = self.p.actions.iter().find(|a| &a.name == n) {
                            (&a.params, &a.result, a.kind == ActionKind::Change, "action")
                        } else if let Some(f) = function {
                            (&f.params, &f.result, false, "function")
                        } else {
                            return Err(format!("native unknown call {n}"));
                        };
                    let loans = if prefix == "function" {
                        crate::pure_rust::parameter_loans(self.p, function.unwrap(), self.physical)
                    } else {
                        vec![false; params.len()]
                    };
                    let mut stored: Vec<_> = (0..args.len()).map(|_| None).collect();
                    if loans.iter().any(|loan| *loan) {
                        let mut later_mutates = false;
                        for (index, (arg, (_, ty))) in args.iter().zip(params).enumerate().rev() {
                            if loans[index] && !later_mutates {
                                stored[index] = self.stored_argument(arg, env).filter(|arg| &arg.value_type == ty);
                            }
                            later_mutates |= ownership::expr_mutates_state(self.p, arg);
                        }
                    }
                    let borrow = stored.iter().any(Option::is_some);
                    let mut bindings = String::new();
                    let mut values = vec![];
                    for (index, (e, (_, t))) in args.iter().zip(params).enumerate() {
                        if let Some(arg) = &stored[index] {
                            let place = self.stored_projection(arg, env, &mut bindings)?;
                            values.push(format!("&{place}"));
                        } else {
                            let (s, _) = self.expr(e, env, Some(t))?;
                            let v = self.fresh();
                            write!(bindings, "let {v}:{rt}={s};", rt = ty(t)?).unwrap();
                            values.push(if borrow && loans[index] { format!("&{v}") } else { v });
                        }
                    }
                    let call = format!("self.{}{prefix}_{}({})", if borrow { "ink_borrowed_" } else { "" }, ident(n), values.join(","));
                    let call = if is_change && matches!(result, T::Result(..)) {
                        format!("transaction::nested_change({call})?")
                    } else {
                        call
                    };
                    (format!("{{{bindings}{call}}}"), result.clone())
                }
            },
            Expr::Method(base, n, args) => {
                let root = if let Expr::Var(v) = &**base {
                    self.p.states.iter().find(|s| &s.name == v)
                } else {
                    None
                };
                if let Some(root) = root {
                    let T::Table(k, v) = &root.ty else {
                        unreachable!()
                    };
                    let field = ident(&root.name);
                    if n=="shared_keys" {
                        let Expr::Var(other)=&args[0] else{return Err("shared_keys root".into());};
                        let other=ident(other);
                        let collection=ty(&T::List(k.clone()))?;
                        return Ok((format!("{{if self.{field}.len()<=self.{other}.len(){{self.{field}.keys().filter(|key|self.{other}.contains_key(*key)).cloned().collect::<{collection}>()}}else{{self.{other}.keys().filter(|key|self.{field}.contains_key(*key)).cloned().collect::<{collection}>()}}}}"),T::List(k.clone())));
                    }
                    if n=="sum_by" || n=="count_where" {
                        let Expr::Lambda(parameter,body)=&args[0] else {return Err("scan lambda".into());};
                        let mut local=env.clone();local.insert(parameter.clone(),*v.clone());
                        let result_type=self.execution.type_of(e).cloned().ok_or("scan result type")?;
                        let (body,_)=self.expr(body,&local,None)?;
                        let iterator=if ownership::expr_mutates_state(self.p,&args[0]) {format!("self.{field}.values().cloned().collect::<Vec<_>>().into_iter()")} else {format!("self.{field}.values()")};
                        if n=="count_where" {return Ok((format!("{{let mut count=BigInt::from(0u8);for {} in {iterator}{{if {body}{{count+=1;}}}}count}}",ident(parameter)),T::Int));}
                        let zero=if result_type==T::Int {"BigInt::from(0u8)".into()} else {format!("0{}",ty(&result_type)?)};
                        let add=if result_type==T::F32 {"temporary::ink_f32_carried(acc+contribution)"} else if result_type==T::F64 {"temporary::ink_f64_carried(acc+contribution)"} else if result_type==T::Int {"acc+contribution"} else {"acc.wrapping_add(contribution)"};
                        return Ok((format!("{{let mut acc={zero};for {} in {iterator}{{let contribution={body};acc={add};}}acc}}",ident(parameter)),result_type));
                    }
                    if n == "values" || n == "keys" {
                        (
                            format!("self.{field}.{}().cloned().collect::<{}>()",n,ty(&T::List(if n=="keys"{k.clone()}else{v.clone()}))?),
                            T::List(if n == "keys" { k.clone() } else { v.clone() }),
                        )
                    } else if ["intersect_keys", "put_many", "remove_many"].contains(&n.as_str()) {
                        let keys = self.expr(&args[0], env, Some(&T::List(k.clone())))?.0;
                        match n.as_str() {
                            // Fewer requested keys than rows: look each one up
                            // (k log n) instead of scanning the table; the
                            // result keeps table (ascending key) order.
                            "intersect_keys" => (format!("{{let requested=({keys});if requested.len()<self.{field}.len(){{let mut found=requested.into_iter().filter(|key|self.{field}.contains_key(key)).collect::<Vec<_>>();found.sort();found.dedup();found.into_iter().collect::<{list}>()}}else{{let selected=requested.into_iter().collect::<std::collections::BTreeSet<_>>();self.{field}.keys().filter(|key|selected.contains(*key)).cloned().collect::<{list}>()}}}}",list=ty(&T::List(k.clone()))?), T::List(k.clone())),
                            "remove_many" => (format!("{{let keys={keys};for key in keys{{self.set_{field}(key,None,false);}}}}"), T::Unit),
                            _ => {
                                let values = self.expr(&args[1], env, Some(&T::List(v.clone())))?.0;
                                (format!("{{let keys={keys};let values={values};if keys.len()!=values.len(){{Err(String::from(\"table bulk length mismatch\"))}}else{{self.{field}.reserve(keys.len());for(key,value)in keys.into_iter().zip(values){{self.set_{field}(key,Some(value),false);}}Ok(())}}}}"), T::Result(Box::new(T::Unit),Box::new(T::String)))
                            }
                        }
                    } else {
                        // Lookups only need the key by reference.
                        let borrowed_key = match &args[0] {
                            Expr::Var(kn)
                                if matches!(n.as_str(), "get" | "contains")
                                    && env.get(kn) == Some(k.as_ref())
                                    && !self.borrowed.contains(kn) =>
                            {
                                self.read(kn);
                                Some(ident(kn))
                            }
                            _ => None,
                        };
                        let key = match borrowed_key {
                            Some(key) => key,
                            None => self.expr(&args[0], env, Some(k))?.0,
                        };
                        match n.as_str() {
                            "get" => (
                                format!("self.{field}.get(&({key})).cloned()"),
                                T::Option(v.clone()),
                            ),
                            "contains" => (format!("self.{field}.contains_key(&({key}))"), T::Bool),
                            "remove" => (
                                format!("{{let key={key};self.set_{field}(key,None,true)}}"),
                                T::Option(v.clone()),
                            ),
                            "insert" | "replace" | "put" => {
                                let (value, _) = self.expr(&args[1], env, Some(v))?;
                                (format!("{{let key={key};let value={value};self.set_{field}(key,Some(value),false);}}"),T::Unit)
                            }
                            _ => return Err(format!("native unsupported table method {n}")),
                        }
                    }
                } else {
                    // A pipeline stage applied directly to stored rows can read
                    // them by reference instead of cloning every row first.
                    let mut by_ref = None;
                    // Actions and derived reads can take &mut self. A table
                    // iterator cannot stay borrowed across those calls.
                    let closure_borrows_self = args
                        .iter()
                        .any(|arg| ownership::expr_mutates_state(self.p, arg));
                    // Without a physical plan, eligible stored-row stages borrow
                    // (the core's row-site eligibility is purely syntactic); a
                    // checked plan decides per site.
                    if self.physical.map_or(true, |plan| ink_core::registry::identity(e).is_ok_and(|id| plan.borrows_row(&id))) {
                    if let Expr::Method(r, m, margs) = base.as_ref() {
                        if let Expr::Var(root) = r.as_ref() {
                            if let Some(state) = self.p.states.iter().find(|s| &s.name == root) {
                                let T::Table(k, v) = &state.ty else {
                                    unreachable!()
                                };
                                match (m.as_str(), margs.as_slice(), n.as_str()) {
                                    ("values", [], "map" | "filter") if !closure_borrows_self => {
                                        by_ref = Some((
                                            format!("self.{}.values()", ident(root)),
                                            T::List(v.clone()),
                                        ))
                                    }
                                    ("get", [key], "map") if !closure_borrows_self => {
                                        let key = match key {
                                            Expr::Var(kn)
                                                if env.get(kn) == Some(k.as_ref())
                                                    && !self.borrowed.contains(kn) =>
                                            {
                                                self.read(kn);
                                                ident(kn)
                                            }
                                            _ => self.expr(key, env, Some(k))?.0,
                                        };
                                        by_ref = Some((
                                            format!("self.{}.get(&({key}))", ident(root)),
                                            T::Option(v.clone()),
                                        ))
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    }
                    let borrowed_rows = by_ref.is_some();
                    let (s, t) = match by_ref {
                        Some(found) => found,
                        None => self.expr(base, env, None)?,
                    };
                    if n == "at_or" {
                        let T::List(inner)=&t else{return Err("native at_or needs List".into());};
                        let (index,_)=self.expr(&args[0],env,Some(&T::U32))?;
                        let (fallback,_)=self.expr(&args[1],env,Some(inner))?;
                        (format!("{{let values={s};let index={index};let fallback={fallback};values.get(index as usize).cloned().unwrap_or(fallback)}}"),*inner.clone())
                    } else if n == "concat" {
                        let (right, _) = self.expr(&args[0], env, Some(&t))?;
                        (format!("{{let mut left={s};let mut right={right};left.append(&mut right);left}}"), t)
                    } else if n == "fold" {
                        let (a, b, tag_a, tag_b) = match &t {
                            T::Option(a) => (a.as_ref().clone(), T::Unit, "Some", "None"),
                            T::Result(a, b) => {
                                (a.as_ref().clone(), b.as_ref().clone(), "Ok", "Err")
                            }
                            _ => return Err("fold receiver".into()),
                        };
                        let target = want
                            .cloned()
                            .or_else(|| self.execution.type_of(e).cloned())
                            .ok_or("fold result")?;
                        let mut codes = vec![];
                        let mut vars = vec![];
                        for (arg, input) in args.iter().zip([a, b]) {
                            let Expr::Lambda(v, body) = arg else {
                                return Err("fold lambda".into());
                            };
                            let mut local = env.clone();
                            local.insert(v.clone(), input);
                            vars.push(ident(v));
                            codes.push(self.expr(body, &local, Some(&target))?.0);
                        }
                        let right = if tag_b == "None" {
                            format!("None=>{{let {}=();{}}}", vars[1], codes[1])
                        } else {
                            format!("Err({})=>{{{}}}", vars[1], codes[1])
                        };
                        let s = if borrowed_rows {
                            format!("({s}).map(Clone::clone)")
                        } else {
                            s
                        };
                        (
                            format!(
                                "match {s} {{{tag_a}({})=>{{{}}},{right}}}",
                                vars[0], codes[0]
                            ),
                            target,
                        )
                    } else if n == "unwrap_or" {
                        let T::Option(inner) = t else { return Err("native unwrap_or needs Option".into()); };
                        let (fallback, _) = self.expr(&args[0], env, Some(&inner))?;
                        (format!("({s}).unwrap_or({fallback})"), *inner)
                    } else if n == "ok_or" {
                        let T::Option(inner) = t else {
                            return Err("native ok_or needs Option".into());
                        };
                        let (e, et) = self.expr(&args[0], env, None)?;
                        (format!("({s}).ok_or({e})"), T::Result(inner, Box::new(et)))
                    } else {
                        let Expr::Lambda(v, b) = &args[0] else {
                            return Err("native method needs lambda".into());
                        };
                        let inner = match (&t, n.as_str()) {
                            (T::List(t), "map" | "filter")
                            | (T::Option(t), "map")
                            | (T::Result(t, _), "map")
                            | (T::Result(_, t), "map_err") => t,
                            _ => return Err(format!("native unsupported method {n}")),
                        };
                        let mut local = env.clone();
                        local.insert(v.clone(), *inner.clone());
                        let (code, out) = self.expr(b, &local, None)?;
                        let (s, out) = match t {
                            T::List(t) => {
                                let mapped = if !borrowed_rows {
                                    format!(
                                        "({s}).into_iter().{n}(|{}|{{{code}}}).collect::<Vec<_>>()",
                                        ident(v)
                                    )
                                } else if n == "filter" {
                                    // Only the retained rows are cloned.
                                    format!(
                                        "{s}.filter(|{}|{{{code}}}).cloned().collect::<Vec<_>>()",
                                        ident(v)
                                    )
                                } else {
                                    format!("{s}.map(|{}|{{{code}}}).collect::<Vec<_>>()", ident(v))
                                };
                                // An aggregate consumes the stage directly.
                                let mapped = if lazy {
                                    self.lazy_done = true;
                                    mapped.strip_suffix(".collect::<Vec<_>>()").ok_or("lazy list stage")?.to_owned()
                                } else {
                                    mapped
                                };
                                let output=if n=="filter"{T::List(t.clone())}else{T::List(Box::new(out.clone()))};
                                let mapped=mapped.replace("collect::<Vec<_>>()",&format!("collect::<{}>()",ty(&output)?));
                                (
                                    mapped,
                                    if n == "filter" {
                                        T::List(t)
                                    } else {
                                        T::List(Box::new(out))
                                    },
                                )
                            }
                            T::Option(_) => (
                                format!("({s}).map(|{}|{{{code}}})", ident(v)),
                                T::Option(Box::new(out)),
                            ),
                            T::Result(a, b) => (
                                format!("({s}).{n}(|{}|{{{code}}})", ident(v)),
                                if n == "map_err" {
                                    T::Result(a, Box::new(out))
                                } else {
                                    T::Result(Box::new(out), b)
                                },
                            ),
                            _ => unreachable!(),
                        };
                        (s, out)
                    }
                }
            }
            Expr::Lambda(..) => return Err("native lambda outside operator".into()),
        };
        Ok((code, t))
    }
    /// Ends every live row borrow before a statement that may take `&mut
    /// self`. A row still read whole is cloned; otherwise only the fields that
    /// are still read are copied into snapshot locals.
    fn release_borrows(
        &mut self,
        rest: &[Statement],
        env: &mut Env,
        out: &mut String,
    ) -> LangResult<()> {
        let live: Vec<String> = self
            .borrowed
            .iter()
            .filter(|b| env.contains_key(*b))
            .cloned()
            .collect();
        if live.is_empty() {
            return Ok(());
        }
        let later = Uses::of_block(self.p, rest);
        for b in live {
            self.borrowed.remove(&b);
            if later.var.get(&b).copied().unwrap_or(0) == 0 {
                continue;
            }
            let row_ty = env[&b].clone();
            let fields: Vec<(String, usize)> = later
                .field
                .iter()
                .filter(|((v, _), _)| *v == b)
                .map(|((_, f), c)| (f.clone(), *c))
                .collect();
            let collides = fields
                .iter()
                .any(|(f, _)| self.binders.contains_key(&format!("{b}__{f}")));
            let record = match &row_ty {
                Type::Named(r) => self.p.records.get(r),
                _ => None,
            };
            if later.whole.get(&b).copied().unwrap_or(0) > 0 || collides || record.is_none() {
                writeln!(
                    out,
                    "let {0}:{1}=<{1} as Clone>::clone({0});",
                    ident(&b),
                    ty(&row_ty)?
                )
                .unwrap();
                continue;
            }
            for (f, count) in fields {
                let field_ty = record
                    .unwrap()
                    .iter()
                    .find(|(x, _)| *x == f)
                    .ok_or("native: unknown field")?
                    .1
                    .clone();
                let alias = format!("{b}__{f}");
                writeln!(
                    out,
                    "let {}:{}={}.{}.clone();",
                    ident(&alias),
                    ty(&field_ty)?,
                    ident(&b),
                    ident(&f)
                )
                .unwrap();
                env.insert(alias.clone(), field_ty);
                self.binders.insert(alias.clone(), 1);
                self.uses.var.insert(alias.clone(), count);
                self.uses.whole.insert(alias.clone(), count);
                self.aliases.insert((b.clone(), f), alias);
            }
        }
        Ok(())
    }
    /// `let row = T.get(key).ok_or(error)?;` may hold a shared borrow of the
    /// stored row instead of cloning it, until `release_borrows` ends it.
    fn borrowed_row<'e>(&self, n: &str, e: &'e Expr) -> Option<(&'e str, &'e Expr, &'e Expr)> {
        if !self.physical.is_some_and(|plan| ink_core::registry::identity(e).is_ok_and(|id| plan.borrows_row(&id))) {return None;}
        let Expr::Try(inner) = e else { return None };
        let Expr::Method(base, m, args) = inner.as_ref() else {
            return None;
        };
        let (m, [err]) = (m.as_str(), args.as_slice()) else {
            return None;
        };
        let Expr::Method(root, get, keys) = base.as_ref() else {
            return None;
        };
        let (Expr::Var(r), [key]) = (root.as_ref(), keys.as_slice()) else {
            return None;
        };
        let ok = m == "ok_or"
            && get == "get"
            && self.p.states.iter().any(|s| &s.name == r)
            && self.binders.get(n) == Some(&1)
            && !ownership::expr_mutates_state(self.p, key)
            && !ownership::expr_mutates_state(self.p, err);
        ok.then_some((r.as_str(), key, err))
    }
    fn block(&mut self, stmts: &[Statement], env: &mut Env, result: &Type) -> LangResult<String> {
        let mut out = String::new();
        for (i, stmt) in stmts.iter().enumerate() {
            if ownership::mutates_state(self.p, stmt) {
                self.release_borrows(&stmts[i..], env, &mut out)?;
            }
            match stmt {
                Statement::Let(n, annotation, e) if self.borrowed_row(n, e).is_some() => {
                    let (root, key, err) = self.borrowed_row(n, e).unwrap();
                    let state = self.p.states.iter().find(|s| s.name == root).unwrap();
                    let Type::Table(k, v) = &state.ty else {
                        unreachable!()
                    };
                    if annotation.as_ref().is_some_and(|a| a != v.as_ref()) {
                        return Err("native: row binding annotation mismatch".into());
                    }
                    let key = match key {
                        Expr::Var(kn)
                            if env.get(kn) == Some(k.as_ref()) && !self.borrowed.contains(kn) =>
                        {
                            self.read(kn);
                            ident(kn)
                        }
                        _ => self.expr(key, env, Some(k))?.0,
                    };
                    let (err, _) = self.expr(err, env, None)?;
                    writeln!(
                        out,
                        "let {}:&{}=self.{}.get(&({key})).ok_or({err})?;",
                        ident(n),
                        ty(v)?,
                        ident(root)
                    )
                    .unwrap();
                    env.insert(n.clone(), *v.clone());
                    self.borrowed.insert(n.clone());
                }
                Statement::Let(n, annotation, e) => {
                    let (s, inferred) = self.expr(e, env, annotation.as_ref())?;
                    let t = annotation.as_ref().unwrap_or(&inferred);
                    writeln!(out, "let {}:{}={s};", ident(n), ty(t)?).unwrap();
                    env.insert(n.clone(), t.clone());
                }
                Statement::Return(e) => {
                    let (s, _) = self.expr(e, env, Some(result))?;
                    writeln!(out, "return {s};").unwrap();
                }
                Statement::If(e, a, b) => {
                    let (s, _) = self.expr(e, env, Some(&Type::Bool))?;
                    let yes = self.block(a, &mut env.clone(), result)?;
                    let no = self.block(b, &mut env.clone(), result)?;
                    writeln!(out, "if {s} {{{yes}}} else {{{no}}}").unwrap();
                }
                Statement::Emit(n, e) => {
                    let (s, _) = self.expr(e, env, Some(&self.p.events[n]))?;
                    writeln!(
                        out,
                        "{{let value={s};self.staged.push(EventData::{}(value));}}",
                        ident(n)
                    )
                    .unwrap();
                }
                Statement::Expr(e) => {
                    // A discarded remove result need not clone the row already
                    // owned by undo. Used results retain their independent value.
                    let discarded_remove = if let Expr::Method(base, n, args) = e {
                        if let Expr::Var(root) = base.as_ref() {
                            self.p
                                .states
                                .iter()
                                .find(|s| s.name == *root)
                                .and_then(|s| {
                                    if n == "remove" && args.len() == 1 {
                                        Some((s, &args[0]))
                                    } else {
                                        None
                                    }
                                })
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let (s, t) = if let Some((root, key)) = discarded_remove {
                        let Type::Table(k, v) = &root.ty else {
                            unreachable!()
                        };
                        let (key, _) = self.expr(key, env, Some(k))?;
                        (
                            format!(
                                "{{let key={key};self.set_{}(key,None,false)}}",
                                ident(&root.name)
                            ),
                            Type::Option(v.clone()),
                        )
                    } else {
                        self.expr(e, env, None)?
                    };
                    writeln!(out, "let _:{}={s};", ty(&t)?).unwrap();
                }
            }
        }
        Ok(out)
    }
}

pub fn emit_selected(selected: &ink_core::optimisation::CheckedSelection) -> LangResult<String> {
    emit_selected_with_table_storage(selected, TableStorage::Ordered)
}
pub fn emit_selected_with_table_storage(selected:&ink_core::optimisation::CheckedSelection,storage:TableStorage)->LangResult<String>{
    lower_selected(selected, storage).map(Emission::into_inline)
}

fn lower_selected(selected: &ink_core::optimisation::CheckedSelection, storage: TableStorage) -> LangResult<Emission> {
    let layout = crate::snapshot::selected_layout(selected)?;
    emit_with_layout(selected.module(), &layout, storage, None, None, None, None)
}

fn floating(t: &Type, p: &Program, seen: &mut BTreeSet<String>) -> bool {
    match t {
        Type::F32 | Type::F64 => true,
        Type::Named(n) if seen.insert(n.clone()) => p
            .records
            .get(n)
            .is_some_and(|fs| fs.iter().any(|(_, t)| floating(t, p, seen))),
        Type::List(t) | Type::Buffer(t) | Type::Vector(t, _) | Type::Option(t) => {
            floating(t, p, seen)
        }
        Type::Result(a, b) | Type::Map(a, b) | Type::Table(a, b) => {
            floating(a, p, seen) || floating(b, p, seen)
        }
        _ => false,
    }
}
pub fn emit(p: &Program) -> LangResult<String> {
    emit_with_table_storage(p, TableStorage::Ordered)
}
/// Emit an already admitted module; this is not an unchecked Program entrypoint.
pub fn emit_checked(module: &ink_core::core::CheckedModule) -> LangResult<String> {
    emit_checked_with_table_storage(module, TableStorage::Ordered)
}
/// Operational implementations of the same fixed finite-map primitive.
/// This choice grants no mathematical rewrite authority. The ordered baseline
/// remains default; callers measure their complete lifecycle before choosing slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableStorage { Ordered, IndexedSlots }
pub fn emit_with_table_storage(p: &Program, storage: TableStorage) -> LangResult<String> {
    emit_checked_with_table_storage(&ink_core::core::CheckedModule::from_source(p.clone())?,storage)
}
pub fn emit_checked_with_table_storage(module: &ink_core::core::CheckedModule, storage: TableStorage) -> LangResult<String> {
    lower_checked(module, storage).map(Emission::into_inline)
}

fn lower_checked(module: &ink_core::core::CheckedModule, storage: TableStorage) -> LangResult<Emission> {
    let layout = crate::snapshot::layout(module.program())?;
    emit_with_layout(module, &layout, storage, None, None, None, None)
}

pub fn emit_planned(plan: &ink_core::planning::CheckedPlan) -> LangResult<String> {
    lower_planned(plan).map(Emission::into_inline)
}

fn lower_planned(plan: &ink_core::planning::CheckedPlan) -> LangResult<Emission> {
    plan.require_record_elision_capability(false)?;
    if plan.protocol().is_some() {
        return Err("target does not support selected state protocol".into());
    }
    // Maintained group folds are supported; dense prefixes are not.
    plan.require_source_storage_capabilities_with_relations(true,false,false,true)?;
    let layout=crate::snapshot::layout(plan.original().program())?;
    let storage=match plan.physical().map(|p|p.plan().tables).unwrap_or_default() {
        ink_core::physical::Tables::Ordered=>TableStorage::Ordered,
        ink_core::physical::Tables::IndexedSlots=>TableStorage::IndexedSlots,
    };
    let views=plan.maintained().map(|v|crate::maintained_native::views(plan.module(),v)).transpose()?;
    let relations=plan.relations().map(|r|crate::relational_native::lower(plan.module(),r)).transpose()?;
    emit_with_layout(plan.module(),&layout,storage,plan.physical(),views.as_ref(),relations.as_ref(),None)
}
const ABI_CONTRACT_FILE: &str = "ink-abi-contract.json";
const WIRE_CONTRACT_FILE: &str = "ink-wire-contract.json";

/// Literal Rust and the adjacent input files read by its `include_str!` declarations.
/// A serialized emission carries source bytes, never a checked module or plan.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectSource {
    pub source: String,
    abi_contract: String,
    wire_contract: String,
}

impl ProjectSource {
    pub fn contracts(&self) -> [(&'static str, &str); 2] {
        [(ABI_CONTRACT_FILE, &self.abi_contract), (WIRE_CONTRACT_FILE, &self.wire_contract)]
    }
}

pub fn project_checked(module: &ink_core::core::CheckedModule, storage: TableStorage) -> LangResult<ProjectSource> {
    lower_checked(module, storage).map(Emission::into_project)
}

pub fn project_selected(selected: &ink_core::optimisation::CheckedSelection, storage: TableStorage) -> LangResult<ProjectSource> {
    lower_selected(selected, storage).map(Emission::into_project)
}

pub fn project_planned(plan: &ink_core::planning::CheckedPlan) -> LangResult<ProjectSource> {
    lower_planned(plan).map(Emission::into_project)
}

struct Emission {
    storage: TableStorage,
    body: String,
    abi_contract: String,
    wire_contract: String,
}

impl Emission {
    fn source(&self, abi: &str, wire: &str) -> String {
        let mut out = String::with_capacity(self.body.len() + abi.len() + wire.len() + 400);
        out.push_str("#![allow(non_camel_case_types,non_snake_case,unused_variables,unused_parens,dead_code)]\n");
        writeln!(out, "pub const INK_TABLE_STORAGE:&str={:?};", match self.storage {
            TableStorage::Ordered => "ordered",
            TableStorage::IndexedSlots => "indexed-slots",
        }).unwrap();
        writeln!(out, "pub const INK_ABI_CONTRACT:&str={abi};").unwrap();
        writeln!(out, "pub const INK_VALUE_ABI:&str={:?};", ink_abi::VALUE_ABI).unwrap();
        writeln!(out, "pub const INK_WIRE_CONTRACT:&str={wire};").unwrap();
        out.push_str(&self.body);
        out
    }

    fn into_inline(self) -> String {
        self.source(&format!("{:?}", self.abi_contract), &format!("{:?}", self.wire_contract))
    }

    fn into_project(self) -> ProjectSource {
        let source = self.source(
            &format!("include_str!({ABI_CONTRACT_FILE:?})"),
            &format!("include_str!({WIRE_CONTRACT_FILE:?})"),
        );
        ProjectSource { source, abi_contract: self.abi_contract, wire_contract: self.wire_contract }
    }
}

pub(crate) fn native_source(
    module: &ink_core::core::CheckedModule,
    layout: &crate::snapshot_wire::Layout,
    storage: TableStorage,
    physical: Option<&ink_core::physical::CheckedPhysicalPlan>,
    output: &mut NativeOutput,
) -> LangResult<String> {
    emit_with_layout(module, layout, storage, physical, None, None, Some(output)).map(|e|e.body)
}

fn emit_with_layout(module: &ink_core::core::CheckedModule, layout: &crate::snapshot_wire::Layout, storage: TableStorage, physical: Option<&ink_core::physical::CheckedPhysicalPlan>, maintained: Option<&crate::maintained_native::Views>, relations:Option<&crate::relational_native::Code>, native:Option<&mut NativeOutput>) -> LangResult<Emission> {
    ink_core::declarations::indexed(module.program(), || {
        emit_indexed(module, layout, storage, physical, maintained, relations, native)
    })
}

fn emit_indexed(module: &ink_core::core::CheckedModule, layout: &crate::snapshot_wire::Layout, storage: TableStorage, physical: Option<&ink_core::physical::CheckedPhysicalPlan>, maintained: Option<&crate::maintained_native::Views>, relations:Option<&crate::relational_native::Code>, mut native:Option<&mut NativeOutput>) -> LangResult<Emission> {
    let p = module.program();
    let views: &[crate::maintained_native::View] = maintained.map(|v| v.0.as_slice()).unwrap_or(&[]);
    let _column_scope=crate::columns::scope(physical)?;
    let action_ir = ink_core::action_ir::CheckedActions::elaborate_with_frozen_roots(module)?;
    let execution = action_ir.execution()?;
    let mut emitter = Emitter {
        p,
        execution: &execution,
        physical,
        serial: 0,
        uses: Uses::default(),
        binders: BTreeMap::new(),
        probe: 0,
        borrowed: BTreeSet::new(),
        aliases: BTreeMap::new(),
        lazy: false,
        lazy_done: false,
    };
    let mut out = String::new();
    // Typed applications call checked actions directly. Constructing a dynamic
    // ABI expands every nested type at every call site, even for private helpers.
    let bridge = if native.is_some() {
        None
    } else {
        let declared = Declared::new(p)?;
        let named = p.records.keys()
            .map(|name| Ok((name.clone(), declared.describe(&Type::Named(name.clone()))?)))
            .collect::<LangResult<BTreeMap<_,_>>>()?;
        let functions = p.functions.iter()
            .map(|f| declared.signature(&f.name, &f.params, &f.result))
            .collect::<LangResult<Vec<_>>>()?;
        let actions = p.actions.iter()
            .map(|a| declared.signature(&a.name, &a.params, &a.result))
            .collect::<LangResult<Vec<_>>>()?;
        // Both interfaces describe the complete source signatures. Avoid
        // serializing the entire program (including bodies) into a second
        // descriptor tree, then retaining both trees throughout emission.
        let wire = ink_abi::wire_contract::described_contract(&functions, &named)?;
        let mut contract = serde_json::json!({"abi":ink_abi::VALUE_ABI});
        contract["functions"] = serde_json::Value::Array(functions);
        contract["actions"] = serde_json::Value::Array(actions);
        let abi = serde_json::to_string(&contract).map_err(|e| e.to_string())?;
        Some((abi, wire, named))
    };
    out.push_str(ink_native_support::TYPED_VALUES_RUST_SOURCE);
    if native.is_some(){
        out.push_str(ink_native_support::SHARED_RECORD_RUST_SOURCE);
    }
    out.push_str(ink_native_support::NUMERIC_INT_RUST_SOURCE);
    if native.is_some() {out.push_str("\npub "); }
    out.push_str("\nmod temporary {\n");
    out.push_str(ink_native_support::OWNED_VALUES_RUST_SOURCE);
    match storage {
        TableStorage::IndexedSlots => out.push_str(ink_native_support::INDEXED_TABLE_RUST_SOURCE),
        TableStorage::Ordered => out.push_str("pub type InkTable<K,V> = std::collections::BTreeMap<K,V>; pub trait TableCapacity {fn reserve(&mut self,additional:usize);} impl<K,V> TableCapacity for InkTable<K,V>{fn reserve(&mut self,_:usize){}}"),
    }
    out.push_str("\n}\n");
    if native.is_some() {out.push_str("pub ");}
    out.push_str("use temporary::{OwnedMap,InkTable,ink_parallel_map,ink_parallel_update};\n");
    if native.is_some() {out.push_str("pub ");}
    out.push_str(if physical.is_some_and(|p|p.plan().buffers==ink_core::physical::Buffers::Direct) {
        "use temporary::DirectBuffer as OwnedBuffer;\n"
    }else{"use temporary::OwnedBuffer;\n"});
    if storage==TableStorage::Ordered {
        if native.is_some() {out.push_str("pub ");}
        out.push_str("use temporary::TableCapacity;\n");
    }
    out.push_str(r#"
impl<T:Clone> Wire for OwnedBuffer<T>{fn from_json(_: &Json)->Result<Self,String>{Err("temporary storage is internal to a pure invocation".into())}fn to_json(&self)->Json{Json::Null}}
impl<K:Ord+Clone+'static,V:Clone+'static> Wire for OwnedMap<K,V>{fn from_json(_: &Json)->Result<Self,String>{Err("temporary storage is internal to a pure invocation".into())}fn to_json(&self)->Json{Json::Null}}
impl<T:Clone> InkDataEq for OwnedBuffer<T>{fn ink_data_eq(&self,_:&Self)->bool{panic!("temporary storage has no value equality")}}
impl<K:Ord+Clone+'static,V:Clone+'static> InkDataEq for OwnedMap<K,V>{fn ink_data_eq(&self,_:&Self)->bool{panic!("temporary storage has no value equality")}}
"#);

    out.push_str(&crate::columns::emit(p,physical)?);
    let mut values=if native.is_some(){std::mem::take(&mut out)}else{String::new()};
    out.push_str("\nmod transaction {\n");
    out.push_str(ink_core::TRANSACTION_RUST_SOURCE);
    out.push_str("\n}\n");

    out.push_str("\nmod portable {\n");
    out.push_str(ink_core::SNAPSHOT_WIRE_RUST_SOURCE);
    out.push_str("\n}\npub use portable::Limits as SnapshotLimits;\n");
    out.push_str(ink_native_support::TYPED_SNAPSHOT_RUST_SOURCE);
    let mut schema=crate::snapshot_code::Builder::new(native.is_some());
    writeln!(out,"fn snapshot_layout()->portable::Layout{{portable::Layout{{program:{:?},schema:{:?},roots:vec![",layout.program,layout.schema).unwrap();
    for (n, k, v) in &layout.roots {
        writeln!(
            out,
            "({n:?}.into(),{},{}),",
            schema.code(k),
            schema.code(v)
        )
        .unwrap();

    }
    out.push_str("],events:vec![");
    for (n, t) in &layout.events {
        writeln!(
            out,
            "({n:?}.into(),{}),",
            schema.code(t)
        )
        .unwrap();
    }
    out.push_str("]}}\n");
    out.push_str(&schema.helpers);
    if native.is_some(){std::mem::swap(&mut out,&mut values);}
    // Nominal IDs remain distinct types even though their native storage is u128.
    for n in &p.ids {
        let id = ident(n);
        writeln!(out,r#"
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)] pub struct {id}(pub u128);
impl Wire for {id} {{
 fn to_json(&self)->Json{{json!(format!("{{:032x}}",self.0))}}
 fn from_json(v:&Json)->Result<Self,String>{{let s=v.as_str().ok_or("ID must be a 32-digit hexadecimal string")?;if s.len()!=32||!s.bytes().all(|b|b.is_ascii_hexdigit()){{return Err("ID must be a 32-digit hexadecimal string".into());}}Ok(Self(u128::from_str_radix(s,16).map_err(|_|"invalid ID")?))}}
}}
"#).unwrap();
    }
    for (n, fs) in &p.records {
        let id = sharing::fields(n);
        if sharing::shared(n) {
            writeln!(out,"pub type l_{n}=InkShared<{id}>;").unwrap();
        }
        let fields = fs
            .iter()
            .map(|(f, t)| Ok(format!("pub {}:{}", ident(f), field_ty(n, t, p)?)))
            .collect::<LangResult<Vec<_>>>()?
            .join(",");
        let eq = if fs.iter().any(|(_, t)| floating(t, p, &mut BTreeSet::new())) {
            ""
        } else {
            ",Eq"
        };
        let debug=if native.as_ref().is_some_and(|app|!app.debug.contains(n)){""}else{"Debug,"};
        writeln!(out,"#[derive(Clone,{debug}PartialEq{eq})] pub struct {id}{{{fields}}}").unwrap();
        if native.as_ref().is_some_and(|app|!app.wire.contains(n)){continue;}
        writeln!(out,"impl Wire for {id} {{fn to_json(&self)->Json{{let mut object=serde_json::Map::new();").unwrap();
        for (f, _) in fs {
            writeln!(out, "object.insert({f:?}.into(),self.{}.to_json());", ident(f)).unwrap();
        }
        // Ingress is total: a wrongly typed value is an error, never a trap.
        writeln!(out,"Json::Object(object)}} fn from_json(v:&Json)->Result<Self,String>{{let obj=v.as_object().ok_or({:?})?;if obj.len()!={}{{return Err({:?}.into());}}Ok(Self{{",format!("expected {n} record object"),fs.len(),format!("record {n} field count mismatch")).unwrap();
        for (f, t) in fs {
            writeln!(
                out,
                "{}:<{} as Wire>::from_json(obj.get({f:?}).ok_or({:?})?)?,",
                ident(f),
                field_ty(n, t, p)?,
                format!("missing {n}.{f}")
            )
            .unwrap();
        }
        out.push_str("})}}\n");
    }
    for (n, variants) in &p.enums {
        let id = ident(n);
        writeln!(out,"#[derive(Clone,Copy,Debug,PartialEq,Eq)] pub enum {id}{{{}}}\nimpl Wire for {id}{{fn to_json(&self)->Json{{match self{{",variants.iter().map(|v|ident(v)).collect::<Vec<_>>().join(",")).unwrap();
        for v in variants {
            writeln!(out, "Self::{}=>json!({:?}),", ident(v), format!("{n}.{v}")).unwrap();
        }
        out.push_str("}}fn from_json(v:&Json)->Result<Self,String>{match v.as_str(){");
        for v in variants {
            writeln!(
                out,
                "Some({:?})=>Ok(Self::{}),",
                format!("{n}.{v}"),
                ident(v)
            )
            .unwrap();
        }
        writeln!(out, "_=>Err({:?}.into())}}}}}}", format!("unknown {n} variant")).unwrap();
    }
    for n in p.ids.iter().chain(p.enums.keys()) {
        writeln!(
            out,
            "impl InkDataEq for {} {{fn ink_data_eq(&self,other:&Self)->bool{{self==other}}}}",
            ident(n)
        )
        .unwrap();
    }
    for (n, fields) in &p.records {
        let comparisons = fields
            .iter()
            .map(|(f, _)| format!("self.{}.ink_data_eq(&other.{})", ident(f), ident(f)))
            .collect::<Vec<_>>();
        writeln!(
            out,
            "impl InkDataEq for {} {{fn ink_data_eq(&self,other:&Self)->bool{{{}}}}}",
            sharing::fields(n),
            if comparisons.is_empty() {
                "true".into()
            } else {
                comparisons.join("&&")
            }
        )
        .unwrap();
    }
    out.push_str("#[derive(Clone,Debug)] pub enum EventData {\n");
    for (n, t) in &p.events {
        writeln!(out, "{}({}),", ident(n), ty(t)?).unwrap();
    }
    out.push_str("}\nimpl EventData {fn wire(&self)->(&'static str,Json){match *self {\n");
    for (n, _) in &p.events {
        writeln!(out, "Self::{}(ref v)=>({n:?},v.to_json()),", ident(n)).unwrap();
    }
    out.push_str("}}}\n");
    if let Some(app)=native.as_mut(){
        app.values=std::mem::replace(&mut out,values);
    }
    if let Some(r)=relations{out.push_str(&r.declarations);}
    out.push_str("enum Undo {\n");
    if let Some(r)=relations{out.push_str("RelationsInit,\n");for(i,p)in r.projections.iter().enumerate(){writeln!(out,"Relation{i}(u64,Option<(u64,{})>,[u64;{}]),",p.payload,r.joins.len()).unwrap();}}
    for s in &p.states {
        let Type::Table(k, v) = &s.ty else {
            unreachable!()
        };
        write!(
            out,
            "{} {{key:{},old:Option<{}>",
            ident(&s.name),
            ty(k)?,
            ty(v)?
        )
        .unwrap();

        out.push_str("},\n");
    }
    for (i, v) in views.iter().enumerate() {
        if v.extremum.is_some() {
            // (contribution, whether one copy was removed)
            writeln!(out, "Maintained{i}(u64,bool),").unwrap();
        } else if v.grouped.is_some() {
            // (group, its previous total when present)
            writeln!(out, "Maintained{i}(u64,Option<{}>),", v.ty).unwrap();
        } else {
            writeln!(out, "Maintained{i}({}),", v.ty).unwrap();
        }
    }
    out.push_str("}\n");
    out.push_str(
        "struct HostTransaction {version:u64,removed:Vec<Event>}\npub struct State {version:u64,staged:Vec<EventData>,outbox:Vec<Event>,undo:Vec<Undo>,host:Option<HostTransaction>,changes:Option<Vec<(bool,Option<Vec<Json>>)>>,\n",
    );
    if relations.is_some(){out.push_str("relations:Option<RelationCache>,relation_action:bool,\n");}
    for s in &p.states {
        let row_type = ty(&s.ty)?;
        writeln!(out, "{}:{row_type},", ident(&s.name)).unwrap();
        let Type::Table(key, _) = &s.ty else {
            unreachable!()
        };
        writeln!(
            out,
            "journal_keys_{}:std::collections::BTreeSet<{}>,",
            ident(&s.name),
            ty(key)?
        )
        .unwrap();
    }
    let mut retained = retained(p, &ink_core::effects::CheckedEffects::derive(&action_ir)?)?;
    // A maintained keep is already constant time; it is not retained.
    for v in views {
        retained.keeps.remove(&v.keep);
        let cache = format!("retained_keep_{}", ident(&v.keep));
        retained.caches.retain(|(c, _)| *c != cache);
    }
    for (i, v) in views.iter().enumerate() {
        if v.extremum.is_some() {
            writeln!(out, "maintained_{i}:std::collections::BTreeMap<u64,u64>,").unwrap();
        } else if v.grouped.is_some() {
            writeln!(out, "maintained_{i}:std::collections::HashMap<u64,{}>,", v.ty).unwrap();
        } else {
            writeln!(out, "maintained_{i}:{},", v.ty).unwrap();
        }
    }
    if let Some(r)=relations{for j in &r.joins{if j.site==ink_core::maintained_relations::Site::Keep{retained.keeps.remove(&j.name);}else{retained.queries.remove(&j.name);}let prefix=if j.site==ink_core::maintained_relations::Site::Keep{"retained_keep_"}else{"retained_query_"};let cache=format!("{prefix}{}",ident(&j.name));retained.caches.retain(|(name,_)|*name!=cache);}}
    for k in p.keeps.iter().filter(|k| retained.keeps.contains(&k.name)) {
        writeln!(out, "retained_keep_{}:Option<{}>,", ident(&k.name), ty(&k.ty)?).unwrap();
    }
    for a in p.actions.iter().filter(|a| retained.queries.contains(&a.name)) {
        writeln!(out, "retained_query_{}:Option<{}>,", ident(&a.name), ty(&a.result)?).unwrap();
    }
    out.push_str("}\nimpl Default for State {fn default()->Self{Self::new()}}\nimpl State {pub fn parallel_statistics()->Json{let(n,ids,last)=temporary::ink_parallel_statistics();json!({\"workers\":n,\"workerIds\":ids,\"lastWorkerIds\":last})} pub fn new()->Self{");
    if !p.frozen.is_empty(){out.push_str("let mut state=");}
    out.push_str("Self{version:0,staged:vec![],outbox:vec![],undo:vec![],host:None,changes:None,\n");
    if relations.is_some(){out.push_str("relations:None,relation_action:false,\n");}
    for s in &p.states {
        let constructor = "InkTable::new()";
        writeln!(out, "{}:{constructor},", ident(&s.name)).unwrap();
        writeln!(
            out,
            "journal_keys_{}:std::collections::BTreeSet::new(),",
            ident(&s.name)
        )
        .unwrap();
    }

    for (cache, _) in &retained.caches {
        writeln!(out, "{cache}:None,").unwrap();
    }
    for (i, v) in views.iter().enumerate() {
        if v.extremum.is_some() {
            writeln!(out, "maintained_{i}:std::collections::BTreeMap::new(),").unwrap();
        } else if v.grouped.is_some() {
            writeln!(out, "maintained_{i}:std::collections::HashMap::new(),").unwrap();
        } else {
            writeln!(out, "maintained_{i}:{},", v.zero).unwrap();
        }
    }
    if p.frozen.is_empty(){out.push_str("}}\n");}else{
        out.push_str("};");
        for (name,rows) in &p.frozen {
            let root=p.states.iter().find(|s|&s.name==name).ok_or("frozen native root")?;
            let Type::Table(k,v)=&root.ty else{return Err("frozen native table".into())};
            let data=serde_json::to_string(rows).map_err(|e|e.to_string())?;
            writeln!(out,"for(key,value)in serde_json::from_str::<Vec<(Json,Json)>>({data:?}).expect(\"checked frozen rows\"){{state.{}.insert(<{} as Wire>::from_json(&key).expect(\"checked frozen key\"),<{} as Wire>::from_json(&value).expect(\"checked frozen value\"));}}",ident(name),ty(k)?,ty(v)?).unwrap();
        }
        if !views.is_empty(){out.push_str("state.rebuild_maintained();");}
        out.push_str("state}\n");
    }
    for v in views {out.push_str(&v.methods);}
    if let Some(r)=relations{out.push_str(&r.methods);}
    if views.iter().any(|v| v.extremum.is_some()) {
        // The fixed multiset controller for word extremum views.
        out.push_str("fn multiset_add(m:&mut std::collections::BTreeMap<u64,u64>,c:u64){*m.entry(c).or_insert(0)+=1;}\nfn multiset_remove(m:&mut std::collections::BTreeMap<u64,u64>,c:u64){if let std::collections::btree_map::Entry::Occupied(mut e)=m.entry(c){if *e.get()>1{*e.get_mut()-=1;}else{e.remove();}}}\n");
    }
    if !views.is_empty() {
        out.push_str("fn rebuild_maintained(&mut self){");
        for (i, v) in views.iter().enumerate() {
            if v.extremum.is_some() {
                writeln!(out, "self.maintained_{i}.clear();for(key,row)in self.{}.iter(){{Self::multiset_add(&mut self.maintained_{i},Self::maintained_{i}_contribution(key,row));}}", ident(&v.table)).unwrap();
            } else if v.grouped.is_some() {
                writeln!(out, "self.maintained_{i}.clear();for(key,row)in self.{}.iter(){{let group=Self::maintained_{i}_group(key,row);let total=Self::maintained_{i}_insert(self.maintained_{i}.get(&group).copied().unwrap_or({zero}),key,row);if total=={zero}{{self.maintained_{i}.remove(&group);}}else{{self.maintained_{i}.insert(group,total);}}}}", ident(&v.table), zero = v.zero).unwrap();
            } else {
                writeln!(out, "self.maintained_{i}=self.{}.iter().fold({},|total,(key,row)|Self::maintained_{i}_insert(total,key,row));", ident(&v.table), v.zero).unwrap();
            }
        }
        out.push_str("}\n");
    }
    out.push_str("pub fn begin_transaction(&mut self)->Result<bool,String>{if self.host.is_some()||!self.undo.is_empty()||!self.staged.is_empty(){return Err(\"transaction already in progress\".into())}self.host=Some(HostTransaction{version:self.version,removed:vec![]});Ok(true)}\n pub fn commit_transaction(&mut self){self.host=None;self.undo.clear();self.clear_journal_keys();}\n pub fn rollback_transaction(&mut self){if let Some(host)=self.host.take(){self.rollback();self.version=host.version;self.outbox.retain(|e|e.commit<=host.version);let mut restored=host.removed;restored.retain(|e|e.commit<=host.version);restored.append(&mut self.outbox);self.outbox=restored;}}\n");
    out.push_str("pub fn version(&self)->u64{self.version}\npub fn outbox(&self)->&[Event]{&self.outbox}\npub fn acknowledge_through(&mut self,commit:u64,position:u64){let old=std::mem::take(&mut self.outbox);for e in old{if(e.commit,e.position)>(commit,position){self.outbox.push(e)}else if let Some(host)=&mut self.host{host.removed.push(e)}}}\n");
    if let Some(typed)=crate::typed_snapshot::checkpoint(p,layout){
        out.push_str("pub fn checkpoint(&self)->Result<Vec<u8>,String>{self.checkpoint_with_limits(SnapshotLimits::default())}\npub fn checkpoint_with_limits(&self,limits:SnapshotLimits)->Result<Vec<u8>,String>{if (self.host.is_none()&&!self.undo.is_empty())||!self.staged.is_empty(){return Err(\"checkpoint requires transaction boundary\".into())}let layout=snapshot_layout();");
        out.push_str(&typed);out.push_str("}\n");
    }else{
    out.push_str("pub fn checkpoint(&self)->Result<Vec<u8>,String>{self.checkpoint_with_limits(SnapshotLimits::default())}\npub fn checkpoint_with_limits(&self,limits:SnapshotLimits)->Result<Vec<u8>,String>{if (self.host.is_none()&&!self.undo.is_empty())||!self.staged.is_empty(){return Err(\"checkpoint requires transaction boundary\".into())}let layout=snapshot_layout();let tables=vec![");
    for (n, _, _) in &layout.roots {
        writeln!(
            out,
            "self.{}.iter().map(|(k,v)|(k.to_json(),v.to_json())).collect(),",
            ident(n)
        )
        .unwrap();
    }
    out.push_str("];let outbox=self.outbox.iter().map(|e|{let(channel,value)=match e.data{");
    for (i, (n, _)) in layout.events.iter().enumerate() {
        writeln!(out, "EventData::{}(ref v)=>({i},v.to_json()),", ident(n)).unwrap();
    }
    out.push_str("};portable::Event{commit:e.commit,position:e.position,channel,value}}).collect();portable::encode(&layout,&portable::Logical{version:self.version,tables,outbox},limits)}\n");
    }
    if let Some(typed)=p.frozen.is_empty().then(||crate::typed_snapshot::restore(p,layout)).flatten(){
        out.push_str("pub fn restore(bytes:&[u8])->Result<Self,String>{Self::restore_with_limits(bytes,SnapshotLimits::default())}\npub fn restore_with_limits(bytes:&[u8],limits:SnapshotLimits)->Result<Self,String>{let layout=snapshot_layout();");
        out.push_str(&typed);
    }else{
    out.push_str("pub fn restore(bytes:&[u8])->Result<Self,String>{Self::restore_with_limits(bytes,SnapshotLimits::default())}\npub fn restore_with_limits(bytes:&[u8],limits:SnapshotLimits)->Result<Self,String>{let layout=snapshot_layout();let logical=portable::decode(&layout,bytes,limits)?;");
    for (name,rows) in &p.frozen {
        let index=layout.roots.iter().position(|(n,_,_)|n==name).ok_or("frozen native snapshot root")?;
        let data=serde_json::to_string(rows).map_err(|e|e.to_string())?;
        writeln!(out,"let fixed=serde_json::from_str::<Vec<(Json,Json)>>({data:?}).map_err(|e|e.to_string())?;if portable::table_bytes(&layout.roots[{index}].1,&layout.roots[{index}].2,&logical.tables[{index}],limits)?!=portable::table_bytes(&layout.roots[{index}].1,&layout.roots[{index}].2,&fixed,SnapshotLimits::default())?{{return Err(\"snapshot changes frozen state: {name}\".into());}}").unwrap();
    }
    out.push_str("let mut state=Self::new();state.version=logical.version;let mut tables=logical.tables.into_iter();");
    for (n, _, _) in &layout.roots {
        let s = p.states.iter().find(|s| &s.name == n).unwrap();
        let Type::Table(k, v) = &s.ty else {
            unreachable!()
        };
        writeln!(out,"for(k,v)in tables.next().unwrap(){{state.{}.insert(<{} as Wire>::from_json(&k)?,<{} as Wire>::from_json(&v)?);}}",ident(n),ty(k)?,ty(v)?).unwrap();
    }
    out.push_str("state.outbox=logical.outbox.into_iter().map(|e|{let data=match e.channel{");
    for (i, (n, _)) in layout.events.iter().enumerate() {
        writeln!(
            out,
            "{i}=>EventData::{}(<{} as Wire>::from_json(&e.value)?),",
            ident(n),
            ty(&p.events[n])?
        )
        .unwrap();
    }
    out.push_str("_=>return Err(\"unknown event channel\".into())};Ok(Event{commit:e.commit,position:e.position,data})}).collect::<Result<Vec<_>,String>>()?;");

    }
    // Auxiliary folds are rebuilt from validated rows, never read from bytes.
    if !views.is_empty() {
        out.push_str("state.rebuild_maintained();");
    }
    for name in &p.contracts.invariant_checks {
        writeln!(out, "if !state.action_{}(){{return Err(\"snapshot violates state invariant\".into());}}", ident(name)).unwrap();
    }
    out.push_str("Ok(state)}\n");

    // A single typed write primitive per root owns its undo entries.
    for s in &p.states {
        let field = ident(&s.name);
        let Type::Table(k, v) = &s.ty else {
            unreachable!()
        };
        // Ordered-map insertion/removal returns the actual previous value.
        // Reuse it for rollback instead of performing a separate lookup.
        writeln!(
            out,
            "fn set_{field}(&mut self,key:{},value:Option<{}>,return_old:bool)->Option<{}>{{",
            ty(k)?,
            ty(v)?,
            ty(v)?
        )
        .unwrap();

        if let Some(r)=relations{out.push_str(&r.before_write(&s.name));}
        let on_table: Vec<usize> = views.iter().enumerate().filter(|(_, v)| v.table == s.name).map(|(i, _)| i).collect();
        if !on_table.is_empty() {
            // Each maintained fold moves by the cell's old and new rows before
            // the table changes; rollback restores the previous totals.
            out.push_str("let next={let prior=self.");
            out.push_str(&field);
            out.push_str(".get(&key);(");
            for i in &on_table {
                if views[*i].extremum.is_some() {
                    write!(out, "(prior.map(|old|Self::maintained_{i}_contribution(&key,old)),value.as_ref().map(|row|Self::maintained_{i}_contribution(&key,row))),").unwrap();
                } else if views[*i].grouped.is_some() {
                    // New totals of the old row's group, then the new row's
                    // (on top of the first when both are the same group).
                    let zero = &views[*i].zero;
                    write!(out, "{{let removed=prior.map(|old|{{let group=Self::maintained_{i}_group(&key,old);(group,Self::maintained_{i}_remove(self.maintained_{i}.get(&group).copied().unwrap_or({zero}),&key,old))}});let inserted=value.as_ref().map(|row|{{let group=Self::maintained_{i}_group(&key,row);let base=match removed{{Some((g,t)) if g==group=>t,_=>self.maintained_{i}.get(&group).copied().unwrap_or({zero})}};(group,Self::maintained_{i}_insert(base,&key,row))}});[removed,inserted]}},").unwrap();
                } else {
                    write!(out, "match(prior,value.as_ref()){{(None,Some(row))=>Self::maintained_{i}_insert(self.maintained_{i},&key,row),(Some(old),Some(row))=>Self::maintained_{i}_replace(self.maintained_{i},&key,old,row),(Some(old),None)=>Self::maintained_{i}_remove(self.maintained_{i},&key,old),(None,None)=>self.maintained_{i}}},").unwrap();
                }
            }
            out.push_str(")};");
            for (n, i) in on_table.iter().enumerate() {
                if views[*i].extremum.is_some() {
                    write!(out, "if next.{n}.0!=next.{n}.1{{if let Some(c)=next.{n}.0{{Self::multiset_remove(&mut self.maintained_{i},c);self.undo.push(Undo::Maintained{i}(c,true));}}if let Some(c)=next.{n}.1{{Self::multiset_add(&mut self.maintained_{i},c);self.undo.push(Undo::Maintained{i}(c,false));}}}}").unwrap();
                } else if views[*i].grouped.is_some() {
                    let zero = &views[*i].zero;
                    write!(out, "for (group,total) in next.{n}.into_iter().flatten(){{let previous=if total=={zero}{{self.maintained_{i}.remove(&group)}}else{{self.maintained_{i}.insert(group,total)}};self.undo.push(Undo::Maintained{i}(group,previous));}}").unwrap();
                } else {
                    write!(out, "self.undo.push(Undo::Maintained{i}(self.maintained_{i}));self.maintained_{i}=next.{n};").unwrap();
                }
            }
            out.push('\n');
        }
        writeln!(out,"let old=match value{{Some(v)=>self.{field}.insert(key.clone(),v),None=>self.{field}.remove(&key)}};").unwrap();
        for (cache, roots) in &retained.caches {
            if roots.contains(&s.name) {
                writeln!(out, "self.{cache}=None;").unwrap();
            }
        }

        write!(
            out,
            "let result=if return_old{{old.clone()}}else{{None}};if self.journal_keys_{field}.insert(key.clone()){{self.undo.push(Undo::{field}{{key,old"
        )
        .unwrap();

        out.push_str("});}\n");
        out.push_str("result}\n");
    }
    // Change reports (the shape the JavaScript lowering's takeChanges uses):
    // each commit compares the rows it journaled with their values now.
    let names = p.states.iter().map(|s| format!("{:?}", s.name)).collect::<Vec<_>>().join(",");
    writeln!(out, "/// Start recording which state paths commits change; see take_changes.\npub fn track_changes(&mut self)->bool{{self.changes=Some(vec![(false,Some(vec![]));{}]);true}}", p.states.len()).unwrap();
    writeln!(out, "/// What commits changed since the last call: the roots whose rows differ\n/// (an identical rewrite changes nothing) and up to 64 changed keys per root\n/// (null past that). `filters` is null: this lowering keeps no filtered views,\n/// so readers count every view of a changed root as changed.\npub fn take_changes(&mut self)->Json{{const NAMES:[&str;{}]=[{names}];let Some(log)=self.changes.as_mut() else{{return json!({{\"all\":true}})}};let mut roots=vec![];let mut keys=serde_json::Map::new();for (i,(changed,k)) in log.iter_mut().enumerate(){{if !*changed{{continue;}}roots.push(json!(NAMES[i]));keys.insert(NAMES[i].into(),k.take().map_or(Json::Null,Json::Array));*changed=false;*k=Some(vec![]);}}json!({{\"all\":false,\"roots\":roots,\"filters\":Json::Null,\"keys\":keys}})}}", p.states.len()).unwrap();
    out.push_str("fn record_changes(&mut self,mark:usize){let Some(log)=self.changes.as_mut() else{return};for undo in &self.undo[mark..]{#[allow(unreachable_patterns)]match undo{\n");
    for (i, s) in p.states.iter().enumerate() {
        let id = ident(&s.name);
        writeln!(out, "Undo::{id}{{key,old}}=>if self.{id}.get(key)!=old.as_ref(){{let entry=&mut log[{i}];entry.0=true;if let Some(k)=entry.1.as_mut(){{let key=key.to_json();if !k.contains(&key){{if k.len()>=64{{entry.1=None;}}else{{k.push(key);}}}}}}}},").unwrap();
    }
    out.push_str("_=>{}}}}\n");
    out.push_str("fn rollback(&mut self){self.rollback_to(0);}
fn rollback_to(&mut self,mark:usize){for undo in self.undo.drain(mark..).rev(){match undo{\n");
    for s in &p.states {
        let id = ident(&s.name);
        write!(out, "Undo::{id}{{key,old").unwrap();

        write!(out,"}}=>{{match old{{Some(v)=>{{self.{id}.insert(key,v);}},None=>{{self.{id}.remove(&key);}}}}").unwrap();

        out.push_str("},\n");
    }
    for (i, v) in views.iter().enumerate() {
        if v.extremum.is_some() {
            writeln!(out, "Undo::Maintained{i}(c,removed)=>{{if removed{{Self::multiset_add(&mut self.maintained_{i},c);}}else{{Self::multiset_remove(&mut self.maintained_{i},c);}}}},").unwrap();
        } else if v.grouped.is_some() {
            writeln!(out, "Undo::Maintained{i}(group,previous)=>{{match previous{{Some(total)=>{{self.maintained_{i}.insert(group,total);}},None=>{{self.maintained_{i}.remove(&group);}}}}}},").unwrap();
        } else {
            writeln!(out, "Undo::Maintained{i}(old)=>{{self.maintained_{i}=old;}},").unwrap();
        }
    }
    if let Some(r)=relations{
        out.push_str("Undo::RelationsInit=>{self.relations=None;},");
        for(i,_)in r.projections.iter().enumerate(){writeln!(out,"Undo::Relation{i}(key,old,totals)=>{{if let Some(c)=self.relations.as_mut(){{Self::relation_{i}_restore(c,key,old);c.totals=totals;}}}},").unwrap();}
    }
    out.push_str("}}");
    for (cache, _) in &retained.caches {
        write!(out, "self.{cache}=None;").unwrap();
    }
    out.push_str(
        "self.clear_journal_keys();self.staged.clear();}\nfn clear_journal_keys(&mut self){",
    );
    for s in &p.states {
        writeln!(out, "self.journal_keys_{}.clear();", ident(&s.name)).unwrap();
    }
    out.push_str("}\n");
    for k in execution.keeps() {
        let body = emitter.expr(&k.value, &Env::new(), Some(&k.ty))?.0;
        let id = ident(&k.name);
        let t = ty(&k.ty)?;
        if let Some(i)=relations.and_then(|r|r.joins.iter().position(|j|j.site==ink_core::maintained_relations::Site::Keep&&j.name==k.name)){
            writeln!(out,"fn keep_{id}(&mut self)->{t}{{self.ensure_relations();self.relations.as_ref().unwrap().totals[{i}]}}").unwrap();
        }else if let Some(i) = views.iter().position(|v| v.keep == k.name && v.grouped.is_none()) {
            match views[i].extremum {
                Some(ink_core::maintained::Order::Max) => writeln!(out, "fn keep_{id}(&mut self)->{t}{{self.maintained_{i}.keys().next_back().copied().unwrap_or({})}}", views[i].zero).unwrap(),
                Some(ink_core::maintained::Order::Min) => writeln!(out, "fn keep_{id}(&mut self)->{t}{{self.maintained_{i}.keys().next().copied().unwrap_or({})}}", views[i].zero).unwrap(),
                None => writeln!(out, "fn keep_{id}(&mut self)->{t}{{self.maintained_{i}}}").unwrap(),
            }
        } else if retained.keeps.contains(&k.name) {
            writeln!(out, "fn keep_{id}(&mut self)->{t}{{if let Some(v)=&self.retained_keep_{id}{{return v.clone();}}let v:{t}={{{body}}};self.retained_keep_{id}=Some(v.clone());v}}").unwrap();
        } else {
            writeln!(out, "fn keep_{id}(&mut self)->{t}{{{body}}}").unwrap();
        }
    }
    let mut parallel_tasks = Vec::new();
    use ink_core::collection_facts::tables::{LiteralTables, Table};
    // A native application's parameter-only plan has already passed this
    // check. Other physical choices retain their full original schedules.
    let ordinary_lists = match physical {
        Some(plan) if native.is_none() => crate::native_app::read_loans_only(plan.plan())?,
        _ => true,
    };
    let tables = ordinary_lists.then(|| LiteralTables::analyse(p));
    for (index,f) in p.functions.iter().enumerate() {
        let inline_hint=if physical.is_some_and(|plan|plan.inlines_function(&f.name)){"#[inline(always)]\n"}else{""};
        let table = tables.as_ref().and_then(|t| t.definitions().get(&index));
        let (mut body, tasks) = crate::pure_rust::body_with_tables(
            p, f, physical, &vec![false; f.params.len()], tables.as_ref(), matches!(table, Some(Table::Literal))
        )?;
        if let Some(table) = table {
            let (signature,private,public)=crate::literal_tables::method(f,index,table,&body)?;
            if let Some(app)=native.as_mut() {
                app.method(index, "", &signature, &private);
            } else {
                writeln!(out, "{signature}{{{private}}}").unwrap();
            }
            body = public;
        }
        parallel_tasks.extend(tasks);
        let params = f
            .params
            .iter()
            .map(|(n, t)| Ok(format!("{}:{}", ident(n), ty(t)?)))
            .collect::<LangResult<Vec<_>>>()?
            .join(",");
        if let Some(app)=native.as_mut(){
            let signature=format!("fn function_{}(&self,{params})->{}",ident(&f.name),ty(&f.result)?);
            app.method(index,inline_hint,&signature,&body);
        }else{
        writeln!(
            out,
            "{inline_hint}{}fn function_{}(&self,{params})->{}{{{body}}}",
            if ink_core::local_collections::owned(&f.result, p)
                || f.params
                    .iter()
                    .any(|(_, t)| ink_core::local_collections::owned(t, p))
            {
                ""
            } else {
                "pub "
            },
            ident(&f.name),
            ty(&f.result)?
        )
        .unwrap();
        }
        let loans=crate::pure_rust::parameter_loans(p,f,physical);
        if loans.iter().any(|b|*b){
            let (body,tasks)=crate::pure_rust::body_with_tables(
                p, f, physical, &loans, tables.as_ref(), false
            )?;
            parallel_tasks.extend(tasks);
            let params=f.params.iter().zip(&loans).map(|((n,t),loan)|Ok(format!("{}:{}{}",ident(n),if *loan{"&"}else{""},ty(t)?))).collect::<LangResult<Vec<_>>>()?.join(",");
            let public=!ink_core::local_collections::owned(&f.result,p)
                && !f.params.iter().any(|(_,t)|ink_core::local_collections::owned(t,p));
            if let Some(app)=native.as_mut(){
                let signature=format!("fn ink_borrowed_function_{}(&self,{params})->{}",ident(&f.name),ty(&f.result)?);
                app.method(index,inline_hint,&signature,&body);
            }else{
                writeln!(out,"{inline_hint}{}fn ink_borrowed_function_{}(&self,{params})->{}{{{body}}}",if public{"pub "}else{""},ident(&f.name),ty(&f.result)?).unwrap();
            }
        }
    }
    for (_, method) in &parallel_tasks {
        out.push_str(method);
        out.push('\n');
    }
    out.push_str("#[cfg(target_arch=\"wasm32\")] pub fn parallel_worker(&self,task:&Json)->Result<Json,String>{let start=task[\"start\"].as_u64().and_then(|x|u32::try_from(x).ok()).ok_or(\"parallel start\")?;let items=task[\"items\"].as_array().ok_or(\"parallel items\")?;let captures=task[\"captures\"].as_array().ok_or(\"parallel captures\")?;temporary::with_parallel_worker(||match task[\"callback\"].as_str().ok_or(\"parallel callback\")?{\n");
    for (name, _) in &parallel_tasks {
        writeln!(
            out,
            "{name:?}=>self.parallel_task_{name}(start,items,captures),"
        )
        .unwrap();
    }
    out.push_str("_=>Err(\"unknown compiled parallel callback\".into()),})}\n");
    for a in execution.actions() {
        let id = ident(&a.name);
        let params = a
            .params
            .iter()
            .map(|(n, t)| Ok(format!("{}:{}", ident(n), ty(t)?)))
            .collect::<LangResult<Vec<_>>>()?
            .join(",");
        let args = a
            .params
            .iter()
            .map(|(n, _)| ident(n))
            .collect::<Vec<_>>()
            .join(",");
        let result = ty(&a.result)?;
        emitter.reset_ownership(&a.params, &a.body);
        let body = emitter.block(&a.body, &mut a.params.iter().cloned().collect(), &a.result)?;
        emitter.clear_ownership();
        if let Some(i)=relations.and_then(|r|r.joins.iter().position(|j|j.site==ink_core::maintained_relations::Site::Query&&j.name==a.name)){
            writeln!(out,"fn action_{id}(&mut self)->{result}{{self.ensure_relations();self.relations.as_ref().unwrap().totals[{i}]}}").unwrap();
        }else if let Some((i, v)) = views.iter().enumerate().find(|(_, v)| v.grouped.is_some() && v.keep == a.name) {
            // A grouped view answers its query by one lookup.
            writeln!(out,"#[allow(unused_parens)] fn action_{id}(&mut self,{params})->{result}{{self.maintained_{i}.get(&({})).copied().unwrap_or({})}}", v.grouped.as_ref().unwrap(), v.zero).unwrap();
        } else if retained.queries.contains(&a.name) {
            writeln!(out,"fn retained_eval_{id}(&mut self)->{result}{{{body}}}\nfn action_{id}(&mut self)->{result}{{if let Some(v)=&self.retained_query_{id}{{return v.clone();}}let v=self.retained_eval_{id}();self.retained_query_{id}=Some(v.clone());v}}").unwrap();
        } else {
            writeln!(out,"fn action_{id}(&mut self,{params})->{result}{{{body}}}").unwrap();
        }
        writeln!(out,"pub fn invoke_view_{id}(&mut self,{params})->Result<OutcomeView<'_,{result}>,String>{{").unwrap();
        if let Some(guard)=p.contracts.precondition_checks.get(&a.name){
            let copied=a.params.iter().map(|(n,_)|format!("{}.clone()",ident(n))).collect::<Vec<_>>().join(",");
            writeln!(out,"if !self.action_{}({copied}){{return Err(\"contract precondition failed\".into());}}",ident(guard)).unwrap();
        }
        if relations.is_some()&&a.kind==ActionKind::Change{out.push_str("self.relation_action=true;");}
        writeln!(out,"self.clear_journal_keys();let mark=self.undo.len();let result=self.action_{id}({args});").unwrap();
        if relations.is_some()&&a.kind==ActionKind::Change{out.push_str("self.relation_action=false;");}
        if a.kind == ActionKind::Query {
            out.push_str(
                "Ok(OutcomeView{result,committed:false,version:self.version,events:&[]})}\n",
            );
        } else {
            out.push_str("let version=match transaction::decide(self.version,");
            out.push_str(if matches!(a.result, Type::Result(..)) { "result.is_ok()" } else { "true" });
            out.push_str("){transaction::Decision::Rollback=>{self.rollback_to(mark);return Ok(OutcomeView{result,committed:false,version:self.version,events:&[]})},transaction::Decision::Exhausted=>{self.rollback_to(mark);return Err(\"commit sequence exhausted\".into())},transaction::Decision::Commit{version}=>version};self.version=version;self.record_changes(mark);if self.host.is_none(){self.undo.clear();}self.clear_journal_keys();let start=self.outbox.len();self.outbox.extend(transaction::publish(version,self.staged.drain(..)).map(|published|Event{commit:published.commit,position:published.position,data:published.value}));Ok(OutcomeView{result,committed:true,version,events:&self.outbox[start..]})}\n");
        }
        writeln!(out,"pub fn invoke_{id}(&mut self,{params})->Result<Outcome<{result}>,String>{{self.invoke_view_{id}({args}).map(OutcomeView::into_owned)}}").unwrap();
    }
    let Some((abi_contract,wire_contract,named))=bridge else{
        out.push_str("}\n");
        return Ok(Emission{storage,body:out,abi_contract:String::new(),wire_contract:String::new()});
    };
    out.push_str("pub fn call_json(&mut self,name:&str,args:&Json)->Result<Json,String>{let args=args.as_array().ok_or(\"arguments must be a JSON array\")?;match name{\n");
    for f in &p.functions {
        if ink_core::local_collections::owned(&f.result, p)
            || f.params
                .iter()
                .any(|(_, t)| ink_core::local_collections::owned(t, p))
        {
            writeln!(
                out,
                "{:?}=>Err(\"temporary storage is internal to a pure invocation\".into()),",
                f.name
            )
            .unwrap();
            continue;
        }
        write!(out, "{:?}=>{{if args.len()!={}{{return Err({:?}.into());}}", f.name, f.params.len(), format!("{} expects {} arguments", f.name, f.params.len())).unwrap();
        let mut argv = vec![];
        for (i, (_, t)) in f.params.iter().enumerate() {
            write!(
                out,
                "let a{i}=<{} as Wire>::from_json(&args[{i}])?;",
                ty(t)?
            )
            .unwrap();
            argv.push(format!("a{i}"));
        }
        if let Some(guard)=p.contracts.precondition_checks.get(&f.name){
            writeln!(out,"if !self.function_{}({}){{return Err(\"contract precondition failed\".into());}}",ident(guard),argv.iter().map(|n|format!("{n}.clone()")).collect::<Vec<_>>().join(",")).unwrap();
        }
        writeln!(
            out,
            "Ok(self.function_{}({}).to_json())}},",
            ident(&f.name),
            argv.join(",")
        )
        .unwrap();
    }
    out.push_str("_=>Err(\"unknown function\".into())}}\n");
    out.push_str("pub fn invoke_json(&mut self,name:&str,args:&Json)->Result<Json,String>{let args=args.as_array().ok_or(\"arguments must be a JSON array\")?;match name{\n");
    for a in &p.actions {
        write!(out, "{:?}=>{{if args.len()!={}{{return Err({:?}.into());}}", a.name, a.params.len(), format!("{} expects {} arguments", a.name, a.params.len())).unwrap();
        let mut argv = vec![];
        for (i, (_, t)) in a.params.iter().enumerate() {
            write!(
                out,
                "let a{i}=<{} as Wire>::from_json(&args[{i}])?;",
                ty(t)?
            )
            .unwrap();
            argv.push(format!("a{i}"));
        }
        writeln!(
            out,
            "Ok(self.invoke_view_{}({})?.to_json())}},",
            ident(&a.name),
            argv.join(",")
        )
        .unwrap();
    }
    out.push_str("_=>Err(\"unknown action\".into())}}}\n");
    out.push_str("\nmod value_wire {\n");
    out.push_str(ink_abi::VALUE_WIRE_RUST_SOURCE);
    out.push_str("\n}\npub use value_wire::Limits as ValueWireLimits;\n");
    out.push_str(ink_native_support::BINARY_VALUES_RUST_SOURCE);
    out.push_str(ink_native_support::DIRECT_VALUES_RUST_SOURCE);
    out.push_str(&emit_binary_values(p, &wire_contract, &named)?);
    Ok(Emission { storage, body: out, abi_contract, wire_contract: wire_contract.to_string() })
}

/// A program's declarations as JSON, serialized once for many descriptions.
struct Declared {
    records: serde_json::Value,
    enums: serde_json::Value,
    ids: serde_json::Value,
}
impl Declared {
    fn new(p: &Program) -> LangResult<Self> {
        let json = |e: serde_json::Error| e.to_string();
        Ok(Self {
            records: serde_json::to_value(&p.records).map_err(json)?,
            enums: serde_json::to_value(&p.enums).map_err(json)?,
            ids: serde_json::to_value(&p.ids).map_err(json)?,
        })
    }
    fn signature(&self, name: &str, params: &[(String, Type)], result: &Type)
        -> LangResult<serde_json::Value>
    {
        let fields = params.iter().map(|(name, ty)| {
            let mut field = serde_json::json!({"name":name});
            field["type"] = self.describe(ty)?;
            Ok(field)
        }).collect::<LangResult<Vec<_>>>()?;
        let mut signature = serde_json::json!({"name":name});
        signature["params"] = serde_json::Value::Array(fields);
        signature["result"] = self.describe(result)?;
        Ok(signature)
    }
    fn describe(&self, t: &Type) -> LangResult<serde_json::Value> {
        ink_abi::describe(t, &self.records, &self.enums, &self.ids)
    }
}
/// The named descriptions `root` can reach through references. A wire schema
/// keeps exactly the references its check visits along these edges, so this
/// closure stands in for the whole table with the same result or error.
fn referenced(root: &serde_json::Value, named: &BTreeMap<String, serde_json::Value>) -> BTreeMap<String, serde_json::Value> {
    fn visit<'a>(t: &'a serde_json::Value, named: &'a BTreeMap<String, serde_json::Value>, found: &mut BTreeSet<&'a str>) {
        let Some(object) = t.as_object() else { return };
        if object.get("kind").and_then(|k| k.as_str()) == Some("ref") {
            if let Some((name, target)) = object.get("name").and_then(|n| n.as_str()).and_then(|n| named.get_key_value(n)) {
                if found.insert(name) { visit(target, named, found); }
            }
        }
        for key in ["element", "ok", "error"] {
            if let Some(inner) = object.get(key) { visit(inner, named, found); }
        }
        for field in object.get("fields").and_then(|f| f.as_array()).into_iter().flatten() {
            if let Some(inner) = field.get("type") { visit(inner, named, found); }
        }
    }
    let mut found = BTreeSet::new();
    visit(root, named, &mut found);
    found.into_iter().map(|name| (name.to_owned(), named[name].clone())).collect()
}
/// Type-directed codec emission; representation strategy still comes from plans.
fn emit_binary_values(
    p: &Program,
    contract: &serde_json::Value,
    named: &BTreeMap<String, serde_json::Value>,
) -> LangResult<String> {
    let mut out = String::new();
    for n in &p.ids {
        let id = ident(n);
        writeln!(out, "impl BinaryValue for {id}{{fn from_binary(v:value_wire::Validated<'_>)->Result<Self,String>{{v.require_kind(\"id\")?;v.require_name({n:?})?;Ok(Self(u128::from_str_radix(v.text()?,16).map_err(|_|\"wire ID\")?))}}fn write_binary(&self,w:&mut value_wire::Encoder)->Result<(),String>{{w.frame(|w|w.bytes(format!(\"{{:032x}}\",self.0).as_bytes()))}}}}").unwrap();
    }
    for (n,fs) in &p.records {
        // `named[n]` is this record's description. The schema check follows
        // references only, so the records it can reach decide the outcome.
        let root = named[n].clone();
        let reachable = referenced(&root, named);
        if ink_abi::value_wire::Schema::new(root, reachable).is_err() { continue; }
        let id = ident(n);
        writeln!(out, "impl BinaryValue for {id}{{fn from_binary(v:value_wire::Validated<'_>)->Result<Self,String>{{v.require_kind(\"record\")?;v.require_name({n:?})?;let mut fields=v.fields()?;Ok(Self{{").unwrap();
        for (f,t) in fs { writeln!(out,"{}:<{} as BinaryValue>::from_binary(fields.next().ok_or(\"wire record field\")??)?,",ident(f),field_ty(n,t,p)?).unwrap(); }
        out.push_str("})}fn write_binary(&self,w:&mut value_wire::Encoder)->Result<(),String>{w.frame(|w|{");
        for (f,_) in fs { writeln!(out,"self.{}.write_binary(w)?;",ident(f)).unwrap(); }
        out.push_str("Ok(())})}}\n");
    }
    for (n,variants) in &p.enums {
        let id = ident(n);
        writeln!(out,"impl BinaryValue for {id}{{fn from_binary(v:value_wire::Validated<'_>)->Result<Self,String>{{v.require_kind(\"enum\")?;v.require_name({n:?})?;match v.text()?{{").unwrap();
        for v in variants { writeln!(out,"{:?}=>Ok(Self::{}),",format!("{n}.{v}"),ident(v)).unwrap(); }
        out.push_str("_=>Err(\"wire enum variant\".into())}}fn write_binary(&self,w:&mut value_wire::Encoder)->Result<(),String>{w.frame(|w|w.bytes(match self{");
        for v in variants { writeln!(out,"Self::{}=>{:?}.as_bytes(),",ident(v),format!("{n}.{v}")).unwrap(); }
        out.push_str("}))}}\n");
    }
    out.push_str("impl State{fn binary_call_frame(&mut self,name:&str,record:value_wire::Validated<'_>,output:&value_wire::Schema,limits:ValueWireLimits)->Result<Vec<u8>,String>{match name{\n");
    for f in &p.functions {
        if contract["functions"][&f.name].get("unsupported").is_some() { continue; }
        writeln!(out,"{:?}=>{{let mut fields=record.fields()?;",f.name).unwrap();
        let mut args = vec![];
        for (i,(_,t)) in f.params.iter().enumerate() {
            writeln!(out,"let a{i}=<{} as BinaryValue>::from_binary(fields.next().ok_or(\"wire argument\")??)?;",ty(t)?).unwrap();
            args.push(format!("a{i}"));
        }
        if let Some(guard) = p.contracts.precondition_checks.get(&f.name) {
            writeln!(out,"if !self.function_{}({}){{return Err(\"contract precondition failed\".into());}}",ident(guard),args.iter().map(|a|format!("{a}.clone()")).collect::<Vec<_>>().join(",")).unwrap();
        }
        writeln!(out,"let result=self.function_{}({});output.encode_with(limits,|w|result.write_binary(w))}},",ident(&f.name),args.join(",")).unwrap();
    }
    out.push_str("_=>Err(\"unsupported binary function\".into())}}}\n");
    Ok(out)
}
