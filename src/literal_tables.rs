//! Private static slices. The normal typed and public functions still
//! produce owned Vecs, including for callers that mutate their results.
use ink_core::collection_facts::tables::{Selection, Table};
use ink_core::core::{Function, Type};
use ink_core::LangResult;
use std::fmt::Write;

fn decision(tree: &Selection<'_>, out: &mut String) {
    match tree {
        Selection::Row(index) => write!(out, "self.ink_literal_{index}()").unwrap(),
        Selection::If {
            operator,
            threshold,
            yes,
            no,
        } => {
            write!(out, "if key{operator}{threshold}u32{{").unwrap();
            decision(yes, out);
            out.push_str("}else{");
            decision(no, out);
            out.push('}');
        }
    }
}

/// The same method group owns both the private slice and the typed
/// entry. Native applications may partition these groups across crates.
pub(super) fn method(
    f: &Function,
    index: usize,
    table: &Table<'_>,
    body: &str,
) -> LangResult<(String, String, String)> {
    let Type::List(item) = &f.result else {
        return Err("invalid table type".into());
    };
    let ty = crate::state_native::ty(item)?;
    let mut code = String::new();
    let (arg, value) = match table {
        Table::Literal => {
            write!(code, "static DATA:&[{ty}]=&[{body}];DATA").unwrap();
            ("", String::new())
        }
        Table::Select(tree) => {
            decision(tree, &mut code);
            (",key:u32", crate::state_native::ident(&f.params[0].0))
        }
    };
    Ok((
        format!("fn ink_literal_{index}(&self{arg})->&'static [{ty}]"),
        code,
        format!("self.ink_literal_{index}({value}).to_vec()"),
    ))
}
