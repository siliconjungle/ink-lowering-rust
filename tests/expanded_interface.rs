use ink_core::{core::CheckedModule, syntax::parse};

fn repeated_records() -> String {
    let mut source = String::from("module Graph;record T0{x:u32,}");
    for i in 1..=27 {
        source.push_str(&format!("record T{i}{{a:T{},b:T{},}}", i - 1, i - 1));
    }
    source
}

#[test]
fn exponential_interface_fails_before_expansion_but_typed_application_is_available() {
    let mut source = repeated_records();
    source.push_str("fn echo(x:T27)->T27{return x;}query read()->u32{return 1;}");
    let module = CheckedModule::from_source(parse(&source).unwrap()).unwrap();
    let error = ink_lowering_rust::state_native::emit_checked(&module)
        .err()
        .unwrap();
    assert!(
        error.contains("type descriptions alone") && error.contains("typed application"),
        "{error}"
    );
    let app = ink_lowering_rust::native_app::project(&module, None, &Default::default()).unwrap();
    assert!(!app.source.is_empty());
}

#[test]
fn private_record_expansion_respects_the_target_contract() {
    let mut source = repeated_records();
    source.push_str("query read()->u32{return 1;}");
    let module = CheckedModule::from_source(parse(&source).unwrap()).unwrap();
    // Rust only needs signatures and the records that support codecs.
    let code = ink_lowering_rust::state_native::emit_checked(&module).unwrap();
    assert!(code.contains("impl BinaryValue for l_T15{"));
    assert!(!code.contains("impl BinaryValue for l_T16{"));
    assert!(!code.contains("impl BinaryValue for l_T27{"));
    assert!(code.contains("struct l_T27"));
}
