//! Limit the size of the JSON entry points independently of program size.
//! In debug Wasm each fallible conversion introduces several compiler locals.
//! With many wide signatures a single match can exceed the engine's limit.

use super::{ident, ty, LangResult, Program, Type};
use std::fmt::Write;

struct Entry<'a> {
    name: &'a str,
    params: &'a [(String, Type)],
    // Actions use the transaction boundary. Pure functions have a result
    // type that must be checked for internal-only owned storage.
    pure_result: Option<&'a Type>,
}

impl Entry<'_> {
    fn weight(&self) -> usize {
        // Include the per-arm checks and result even for a nullary entry.
        2 + self.params.len()
    }

    fn arm(&self, out: &mut String, program: &Program) -> LangResult<()> {
        let name = self.name;
        if let Some(result) = self.pure_result {
            let owned = |t| ink_core::local_collections::owned(t, program);
            if owned(result) || self.params.iter().any(|(_, t)| owned(t)) {
                writeln!(
                    out,
                    "{name:?}=>Err(\"temporary storage is internal to a pure invocation\".into()),"
                )
                .unwrap();
                return Ok(());
            }
        }
        let count = self.params.len();
        let error = format!("{name} expects {count} arguments");
        write!(
            out,
            "{name:?}=>{{if args.len()!={count}{{return Err({error:?}.into());}}"
        )
        .unwrap();
        let mut argv = Vec::with_capacity(count);
        for (i, (_, t)) in self.params.iter().enumerate() {
            write!(
                out,
                "let a{i}=<{} as Wire>::from_json(&args[{i}])?;",
                ty(t)?
            )
            .unwrap();
            argv.push(format!("a{i}"));
        }
        if self.pure_result.is_some() {
            if let Some(guard) = program.contracts.precondition_checks.get(name) {
                let copies = argv
                    .iter()
                    .map(|v| format!("{v}.clone()"))
                    .collect::<Vec<_>>();
                writeln!(out, "if !self.function_{}({}){{return Err(\"contract precondition failed\".into());}}", ident(guard), copies.join(",")).unwrap();
            }
            writeln!(
                out,
                "Ok(self.function_{}({}).to_json())}},",
                ident(name),
                argv.join(",")
            )
            .unwrap();
        } else {
            writeln!(
                out,
                "Ok(self.invoke_view_{}({})?.to_json())}},",
                ident(name),
                argv.join(",")
            )
            .unwrap();
        }
        Ok(())
    }
}

// A single wide signature always gets an arm. This is a partitioning
// threshold for generated code, never a limit on checked programs.
const GROUP_WEIGHT: usize = 128;

fn groups<'a, 'p>(entries: &'a mut [Entry<'p>]) -> Vec<&'a [Entry<'p>]> {
    if entries.iter().map(Entry::weight).sum::<usize>() <= GROUP_WEIGHT {
        return vec![entries];
    }
    entries.sort_unstable_by_key(|entry| entry.name);
    let mut groups = Vec::new();
    let mut start = 0;
    let mut weight = 0;
    for (i, entry) in entries.iter().enumerate() {
        if start < i && weight + entry.weight() > GROUP_WEIGHT {
            groups.push(&entries[start..i]);
            start = i;
            weight = 0;
        }
        weight += entry.weight();
    }
    groups.push(&entries[start..]);
    groups
}

fn dispatch(
    out: &mut String,
    p: &Program,
    method: &str,
    kind: &str,
    mut entries: Vec<Entry<'_>>,
) -> LangResult<()> {
    write!(out, "pub fn {method}(&mut self,name:&str,args:&Json)->Result<Json,String>{{let args=args.as_array().ok_or(\"arguments must be a JSON array\")?;").unwrap();
    let groups = groups(&mut entries);
    // Compare the exact same UTF-8 names used in the match. Route by the
    // inclusive upper bound of each group. The last group handles the tail.
    if groups.len() > 1 {
        out.push_str("let cut:&[&str]=&[");
        for group in &groups[..groups.len() - 1] {
            write!(out, "{:?},", group.last().unwrap().name).unwrap();
        }
        out.push_str("];match cut.partition_point(|x|*x<name){\n");
        for i in 0..groups.len() {
            let arm = if i + 1 == groups.len() {
                "_".to_owned()
            } else {
                i.to_string()
            };
            writeln!(out, "{arm}=>self.__ink_{method}_{i}(name,args),").unwrap();
        }
        out.push_str("}}\n");
    }
    for (i, group) in groups.iter().enumerate() {
        if groups.len() > 1 {
            // Keep each group separate even when the generated crate uses LTO.
            write!(out, "#[inline(never)]\nfn __ink_{method}_{i}(&mut self,name:&str,args:&[Json])->Result<Json,String>{{").unwrap();
        }
        out.push_str("match name{\n");
        for entry in *group {
            entry.arm(out, p)?;
        }
        write!(out, "_=>Err(\"unknown {kind}\".into())}}}}").unwrap();
        if i + 1 < groups.len() {
            out.push('\n');
        }
    }
    Ok(())
}

pub(super) fn emit(out: &mut String, p: &Program) -> LangResult<()> {
    let functions = p
        .functions
        .iter()
        .map(|f| Entry {
            name: &f.name,
            params: &f.params,
            pure_result: Some(&f.result),
        })
        .collect();
    dispatch(out, p, "call_json", "function", functions)?;
    out.push('\n');
    let actions = p
        .actions
        .iter()
        .map(|a| Entry {
            name: &a.name,
            params: &a.params,
            pure_result: None,
        })
        .collect();
    dispatch(out, p, "invoke_json", "action", actions)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_bound_conversion_work_and_preserve_every_entry() {
        let names: Vec<_> = (0..221).rev().map(|i| format!("item_{i}")).collect();
        let params = vec![("value".to_owned(), Type::U32); 128];
        let mut entries: Vec<_> = names
            .iter()
            .enumerate()
            .map(|(i, name)| Entry {
                name,
                params: &params[..[0, 1, 17, 63, 127, 128][i % 6]],
                pure_result: None,
            })
            .collect();
        let chunks = groups(&mut entries);
        let mut expected = names.clone();
        expected.sort();
        let actual: Vec<_> = chunks
            .iter()
            .flat_map(|g| g.iter().map(|e| e.name))
            .collect();
        assert_eq!(actual, expected);
        let bounds: Vec<_> = chunks[..chunks.len() - 1]
            .iter()
            .map(|g| g.last().unwrap().name)
            .collect();
        for (i, chunk) in chunks.iter().enumerate() {
            assert!(!chunk.is_empty());
            assert!(
                chunk.len() == 1 || chunk.iter().map(Entry::weight).sum::<usize>() <= GROUP_WEIGHT
            );
            for entry in *chunk {
                assert_eq!(bounds.partition_point(|x| *x < entry.name), i);
            }
        }
    }

    #[test]
    fn empty_and_small_modules_keep_one_dispatch_in_declaration_order() {
        let mut entries: Vec<_> = ["z", "aa", "b"]
            .iter()
            .map(|name| Entry {
                name,
                params: &[],
                pure_result: Some(&Type::U32),
            })
            .collect();
        let small = groups(&mut entries);
        assert_eq!(small.len(), 1);
        assert_eq!(small[0][0].name, "z");
        let empty = groups(&mut []);
        assert_eq!(empty.len(), 1);
        assert!(empty[0].is_empty());
    }
}
