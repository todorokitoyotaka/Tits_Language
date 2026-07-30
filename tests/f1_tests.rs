use tits::ast::Phase;
use tits::engine::Evaluator;

#[test]
fn test_phase_arithmetic() {
    let p1 = Phase::new(1, 4);
    let p2 = Phase::new(3, 4);
    let sum = p1.add(p2);
    assert_eq!(sum.to_string(), "1");
    assert!(sum.is_zero()); // 1/1 % 1 == 0

    let p3 = Phase::new(1, 3);
    let scaled = p3.mul_scalar(3);
    assert!(scaled.is_zero());
}

#[test]
fn test_rotate_fusion() {
    let mut eval = Evaluator::new();
    let code = "
        net r1 = R(1/6);
        net r2 = R(2/6);
        link r1 ~ r2;
        eval;
    ";
    let res = eval.execute_code(code).expect("Execution failed");
    assert!(res.contains("Evaluated to normal form"));

    // R(1/6) + R(2/6) = R(1/2) のノードが誕生していること
    let spec = eval.analyze_spectrum();
    assert_eq!(spec.node_count, 1);
    assert_eq!(spec.accum_phase, Phase::new(1, 2));
}

#[test]
fn test_zero_annihilation() {
    let mut eval = Evaluator::new();
    let code = "
        net z1 = Zero;
        net z2 = Zero;
        link z1 ~ z2;
        eval;
    ";
    eval.execute_code(code).expect("Execution failed");
    let spec = eval.analyze_spectrum();
    assert_eq!(spec.node_count, 0);
}

#[test]
fn test_pair_decomposition() {
    let mut eval = Evaluator::new();
    let code = "
        net p1 = Pair;
        net p2 = Pair;
        link p1.0 ~ p2.0;
        step;
    ";
    let res = eval.execute_code(code).expect("Execution failed");
    assert!(res.contains("Reduced active pair"));
    let spec = eval.analyze_spectrum();
    assert_eq!(spec.node_count, 0);
}

#[test]
fn test_galois_action() {
    let mut eval = Evaluator::new();
    let code = "
        net g = Galois(5);
        net r = R(1/5);
        link g ~ r;
        eval;
    ";
    eval.execute_code(code).expect("Execution failed");
    let spec = eval.analyze_spectrum();
    // 5 * (1/5) = 1 (mod 1 -> 0)
    assert!(spec.accum_phase.is_zero());
}
