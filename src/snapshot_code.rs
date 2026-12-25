//! Literal Rust spelling of the target-independent snapshot schema.
use ink_core::snapshot_wire::Schema;
pub fn schema_code(s: &Schema) -> String {
    Builder::new(false).code(s)
}

// Rust builds cleanup paths for each partially constructed vec!. For large
// nested layouts this can dominate MIR generation. Factor the constructor for
// each distinct record, keeping the logical schema and field order unchanged.
pub(crate) struct Builder {
    factor: bool,
    names: std::collections::BTreeMap<String, usize>,
    pub helpers: String,
}
impl Builder {
    pub fn new(factor: bool) -> Self {
        Self {
            factor,
            names: Default::default(),
            helpers: String::new(),
        }
    }
    pub fn code(&mut self, s: &Schema) -> String {
        let literal = match s {
            Schema::Unit => "portable::Schema::Unit".into(),
            Schema::Bool => "portable::Schema::Bool".into(),
            Schema::U32 => "portable::Schema::U32".into(),
            Schema::U64 => "portable::Schema::U64".into(),
            Schema::I32 => "portable::Schema::I32".into(),
            Schema::F32 => "portable::Schema::F32".into(),
            Schema::F64 => "portable::Schema::F64".into(),
            Schema::Vector(a, n) => {
                format!("portable::Schema::Vector(Box::new({}),{n})", self.code(a))
            }
            Schema::Int => "portable::Schema::Int".into(),
            Schema::String => "portable::Schema::String".into(),
            Schema::Id => "portable::Schema::Id".into(),
            Schema::List(a) => format!("portable::Schema::List(Box::new({}))", self.code(a)),
            Schema::Option(a) => format!("portable::Schema::Option(Box::new({}))", self.code(a)),
            Schema::Result(a, b) => format!(
                "portable::Schema::Result(Box::new({}),Box::new({}))",
                self.code(a),
                self.code(b)
            ),
            Schema::Record(fs) => format!(
                "portable::Schema::Record(vec![{}])",
                fs.iter()
                    .map(|(n, t)| format!("({n:?}.into(),{})", self.code(t)))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Schema::Bind(n, t) => format!(
                "portable::Schema::Bind({n:?}.into(),Box::new({}))",
                self.code(t)
            ),
            Schema::Ref(n) => format!("portable::Schema::Ref({n:?}.into())"),
            Schema::Enum(v) => format!(
                "portable::Schema::Enum(vec![{}])",
                v.iter()
                    .map(|n| format!("{n:?}.into()"))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        };
        if !self.factor || !matches!(s, Schema::Record(_)) {
            return literal;
        }
        let i = self.names.len();
        let id = *self.names.entry(literal.clone()).or_insert(i);
        if id == i {
            use std::fmt::Write;
            writeln!(
                self.helpers,
                "#[inline(never)] fn ink_record_schema_{id}()->portable::Schema{{{literal}}}"
            )
            .unwrap();
        }
        format!("ink_record_schema_{id}()")
    }
}
