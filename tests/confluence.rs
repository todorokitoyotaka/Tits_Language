//! Random nets, reduced in random orders. Lean proves the outcome cannot depend
//! on the order; this checks that the Rust code implements that system.
//!
//! With `TITS_CERT_DIR` set, certificates are written there for the Lean checker.

use tits::engine::Evaluator;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn random_program(rng: &mut Rng) -> String {
    let level = [1, 2, 5, 6, 8, 12][rng.below(6)];
    let units: Vec<u64> = (1..=level).filter(|&k| tits::phase::gcd(k, level) == 1).collect();
    let mut code = format!("field F1^{level};\n");
    let mut principal = Vec::new();
    let mut other = Vec::new();
    for i in 0..3 + rng.below(12) {
        let (node, arity) = match rng.below(8) {
            0 => ("Zero".to_string(), 1),
            1 | 2 => ("Pair".to_string(), 3),
            3 | 4 => ("Fork".to_string(), 3),
            5 | 6 => (format!("R({}/{level})", rng.below(level as usize)), 2),
            _ => (format!("Galois({})", units[rng.below(units.len())]), 2),
        };
        code += &format!("net n{i} = {node};\n");
        principal.push(format!("n{i}.0"));
        other.extend((1..arity).map(|p| format!("n{i}.{p}")));
    }
    // Favour principal-principal links, so that there is something to reduce.
    let take = |v: &mut Vec<String>, rng: &mut Rng| v.swap_remove(rng.below(v.len()));
    while principal.len() >= 2 && rng.below(8) > 0 {
        let (a, b) = (take(&mut principal, rng), take(&mut principal, rng));
        code += &format!("link {a} ~ {b};\n");
    }
    other.append(&mut principal);
    while other.len() >= 2 && rng.below(10) > 0 {
        let (a, b) = (take(&mut other, rng), take(&mut other, rng));
        code += &format!("link {a} ~ {b};\n");
    }
    code
}

// Four independent shards, so that cargo runs them in parallel.
#[test]
fn order_does_not_matter_1() {
    shard(1, 0x9e3779b97f4a7c15)
}
#[test]
fn order_does_not_matter_2() {
    shard(2, 0xbf58476d1ce4e5b9)
}
#[test]
fn order_does_not_matter_3() {
    shard(3, 0x94d049bb133111eb)
}
#[test]
fn order_does_not_matter_4() {
    shard(4, 0x2545f4914f6cdd1d)
}

fn shard(id: usize, seed: u64) {
    const LIMIT: usize = 300;
    let mut rng = Rng(seed);
    let dir = std::env::var_os("TITS_CERT_DIR").map(std::path::PathBuf::from);
    let (mut normal, mut commuted, mut looped, mut written) = (0, 0, 0, 0);
    for case in 0..750 {
        let code = random_program(&mut rng);
        let start = Evaluator::load(&code).unwrap_or_else(|e| panic!("{}", e.render("random", &code)));
        let mut fast = start.clone();
        if !fast.reduce(LIMIT, |_| {}) {
            // By the theorem, no order can finish within the limit either.
            let mut other = start.clone();
            assert!(!other.reduce_by(LIMIT, |rs| rng.below(rs.len())), "case {case}\n{code}");
            continue;
        }
        normal += 1;
        commuted += (fast.net.names.len() > start.net.names.len()) as usize;
        looped += !fast.net.loops.is_empty() as usize;
        for _ in 0..4 {
            let mut other = start.clone();
            assert!(other.reduce_by(LIMIT, |rs| rng.below(rs.len())), "case {case}\n{code}");
            assert_eq!(other.net.canonical(), fast.net.canonical(), "case {case}\n{code}");
            assert_eq!(other.stats, fast.stats, "case {case}\n{code}");
        }
        if let Some(dir) = &dir
            && written < 50
            && (fast.net.names.len() > start.net.names.len() || !fast.net.loops.is_empty())
        {
            let cert = Evaluator::certify(&code, LIMIT).unwrap();
            std::fs::write(dir.join(format!("random-{id}-{written:02}.cert")), cert).unwrap();
            written += 1;
        }
    }
    println!("shard {id}: {normal} of 750 reached normal form; {commuted} with commutation, {looped} with loops");
    assert!(normal > 250 && commuted > 50 && looped > 25);
}
