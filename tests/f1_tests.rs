use tits::engine::Evaluator;
use tits::phase::Level;

fn run(code: &str) -> Evaluator {
    let mut e = Evaluator::new();
    e.execute_code(code).unwrap_or_else(|err| panic!("{}", err.render("test", code)));
    e
}
fn error(code: &str) -> String {
    Evaluator::new().execute_code(code).unwrap_err().to_string()
}
fn wire_labels(e: &Evaluator) -> Vec<String> {
    e.net.wires().map(|w| e.net.level.show(e.net.visible_label(w))).collect()
}

// The rules documented in 0.1.

#[test]
fn rotations_fuse_by_addition() {
    let e = run("net a = R(1/6); net b = R(2/6); link a ~ b; eval;");
    assert_eq!(wire_labels(&e), ["R(1/2)"]);
}

#[test]
fn full_turn_is_a_bare_wire() {
    let e = run("net a = R(1/4); net b = R(3/4); link a ~ b; eval;");
    assert_eq!(wire_labels(&e), ["1"]);
}

#[test]
fn zeros_annihilate() {
    let e = run("net a = Zero; net b = Zero; link a ~ b; eval;");
    assert!(e.net.canonical().is_empty());
}

#[test]
fn zero_absorbs_labels() {
    let e = run("net z = Zero; net r = R(1/3); link z ~ r; eval;");
    assert_eq!((e.net.cells().count(), wire_labels(&e)), (1, vec!["1".to_string()]));
}

#[test]
fn pairs_decompose_and_keep_their_open_ports() {
    let e = run("net p = Pair; net q = Pair; link p ~ q; step;");
    assert_eq!(e.net.canonical(), ["wire 1.1 2.1 0 0", "wire 1.2 2.2 0 0"]);
}

#[test]
fn galois_multiplies_the_phase_and_survives() {
    let mut e = run("field F1^6; net g = Galois(5); net r = R(1/6); link g ~ r; eval;");
    assert_eq!(e.net.wires().count(), 1);
    let w = e.net.wires().next().unwrap();
    // Read from g.1 to r.1; the wire may be stored in either direction.
    let l = e.net.level;
    let g = if e.net.names[w.x] == tits::net::Name::Port(1, 1) { w.label } else { l.flip(w.label) };
    assert_eq!(l.show(g), "R(5/6)·Galois(5)");
    assert_eq!(e.step(), None);
}

// Regressions: defects of 0.1.

/// 0.1 left either `Zero` alone or `Zero` plus a stray `R(2/5)`, at random.
#[test]
fn zero_reaches_through_fused_rotations() {
    let e = run("net z = Zero; net a = R(1/5); net b = R(1/5); link z.0 ~ a.1; link a.0 ~ b.0; eval;");
    assert_eq!(e.net.cells().count(), 1);
    assert_eq!(wire_labels(&e), ["1"]);
}

/// 0.1 stopped at `Pair ~ R` and could skip redexes elsewhere.
#[test]
fn no_pair_of_cells_is_stuck() {
    let nodes = ["Zero", "Pair", "Fork"];
    for a in nodes {
        for b in nodes {
            let e = run(&format!("net a = {a}; net r = R(1/3); net b = {b}; link a.0 ~ r.0; link r.1 ~ b.0; eval;"));
            assert!(e.net.redexes().is_empty(), "{a} {b}");
            assert_eq!(e.stats.meets, 1, "{a} {b}");
        }
    }
}

/// 0.1 kept a wire between two deleted nodes.
#[test]
fn linked_auxiliary_ports_become_loops() {
    let e = run("net p = Pair; net q = Pair; link p.0 ~ q.0; link p.1 ~ q.1; eval;");
    assert_eq!(e.net.canonical(), ["loop 0 0", "wire 1.2 2.2 0 0"]);
}

/// 0.1 overflowed `i32`.
#[test]
fn many_denominators() {
    let e = run("net a = R(1/65537); net b = R(1/65521); link a ~ b; eval;");
    assert_eq!(e.net.level.get(), 65537 * 65521);
    assert!(error("net a = R(1/4294967291); net b = R(1/65521);").contains("too large"));
}

#[test]
fn step_limit_is_reported() {
    let mut e = Evaluator::new();
    let out = e.execute_code("net a = R(1/2); net b = R(1/2); net c = R(1/2); link a.1 ~ b.0; link b.1 ~ c.0; eval 1; eval;").unwrap();
    assert!(out.contains("not yet in normal form"));
    assert!(out.contains("Normal form after 3 steps"));
}

// Diagnostics.

#[test]
fn errors() {
    for (code, want) in [
        ("net g = Galois(2); net r = R(1/6);", "1:1: Galois(2) is not an automorphism"),
        ("net a = Zero;\nnet b = Zero;\nlink a ~ b;\nlink a ~ b;", "4:6: port a.0 is already connected"),
        ("net a = Zero; link a.3 ~ a.0;", "`a` has ports 0 to 0, not 3"),
        ("net a = Zero; link a ~ a;", "a port cannot be linked to itself"),
        ("net a = Zero; link a ~ q;", "no net is called `q`"),
        ("net a = Zero; net a = Pair;", "`a` is already defined"),
        ("net a = Zero; net b = Zero; link a ~ b; eval; net c = Zero; link a ~ c;", "consumed"),
        ("field F1^4; net r = R(1/3);", "R(1/3) is not in F1^4"),
        ("net r = R(1/0);", "denominator must be positive"),
        ("net r = R(99999999999999999999);", "too large"),
        ("net r = Blob;", "no node or atom is called `Blob`"),
        ("atom a(x) { net b = a; }", "no node or atom is called `a`"),
        ("atom a(x, y) { net z = Zero; link x ~ z; } net i = a;", "never connects its port `y`"),
        ("atom a(x) { net p = Pair; link x ~ p.0; link x ~ p.1; } net i = a;", "port `x` is already connected"),
        ("atom a(x) { eval; }", "may contain only"),
        ("net é = Zero; net b = §;", "unexpected character"),
    ] {
        let got = error(code);
        assert!(got.contains(want), "{code}\n  got: {got}\n  want: {want}");
    }
}

#[test]
fn failed_input_changes_nothing() {
    let mut e = run("net a = Zero;");
    let before = e.net.canonical();
    assert!(e.execute_code("net b = Pair; link b ~ nope;").is_err());
    assert_eq!(e.net.canonical(), before);
}

#[test]
fn level_grows_in_the_repl_until_galois_fixes_it() {
    let mut e = run("net a = R(1/2);");
    e.execute_code("net b = R(1/3); link a.0 ~ b.0; eval;").unwrap();
    assert_eq!(wire_labels(&e), ["R(5/6)"]);
    e.execute_code("net g = Galois(5);").unwrap();
    assert!(e.execute_code("net c = R(1/7);").is_err());
}

#[test]
fn atoms_expand() {
    let e = run("atom turn(a, b) { net r = R(1/3); link a ~ r.0; link r.1 ~ b; }
                 atom twice(a, b) { net x = turn; net y = turn; link a ~ x.0; link x.1 ~ y.0; link y.1 ~ b; }
                 net t = twice; eval;");
    assert_eq!(wire_labels(&e), ["R(2/3)"]);
}

/// The group laws proved in `Phase.lean`, on the Rust arithmetic.
#[test]
fn label_group_laws() {
    for n in 1..=12 {
        let l = Level::new(n).unwrap();
        let all: Vec<_> = (0..n as i64)
            .flat_map(|r| (0..n).filter_map(move |k| Some(l.mul(l.rotation(r, n)?, l.galois(k)?))))
            .collect();
        for &g in &all {
            assert_eq!(l.flip(l.flip(g)), g);
            assert_eq!(l.loop_class(l.flip(g)), l.loop_class(g));
            assert_eq!(l.loop_class(l.loop_class(g)), l.loop_class(g));
            for &h in &all {
                assert_eq!(l.flip(l.mul(g, h)), l.mul(l.flip(h), l.flip(g)));
                assert_eq!(l.loop_class(l.mul(g, h)), l.loop_class(l.mul(h, g)));
            }
        }
    }
}

#[test]
fn long_chains_reduce_in_linear_time() {
    let n = 50_000;
    let mut code = String::from("net r0 = R(1/7);");
    for i in 1..n {
        code += &format!("net r{i} = R(1/7); link r{}.1 ~ r{i}.0;", i - 1);
    }
    let e = run(&(code + "eval;"));
    assert_eq!(e.stats.fuses, 2 * (n - 1));
    assert_eq!(wire_labels(&e), [format!("R({}/7)", n % 7)]);
}
