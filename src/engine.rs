//! Elaboration of programs into nets, and evaluation.

use crate::cert;
use crate::net::{Action, Cell, Name, NameId, Net, Redex};
use crate::parser::{Error, Kind, Node, Port, Pos, Stmt, parse};
use crate::phase::{Level, lcm};
use std::collections::HashMap;
use std::fmt::Write;

pub const DEFAULT_STEP_LIMIT: usize = 1_000_000;

#[derive(Debug, Clone)]
struct Atom {
    ports: Vec<String>,
    body: Vec<Stmt>,
}

/// Names in scope: each net's ports, or a single bare port inside an atom.
type Scope = HashMap<String, Vec<NameId>>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Stats {
    pub meets: usize,
    pub fuses: usize,
}

impl Stats {
    pub fn total(self) -> usize {
        self.meets + self.fuses
    }
    fn count(&mut self, a: &Action) {
        match a {
            Action::Meet(..) => self.meets += 1,
            Action::Fuse(..) => self.fuses += 1,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Evaluator {
    pub net: Net,
    pub stats: Stats,
    scope: Scope,
    atoms: HashMap<String, Atom>,
    labels: HashMap<NameId, String>,
    nodes: usize,
    level_fixed: bool,
}

impl Default for Evaluator {
    fn default() -> Self {
        Self::new()
    }
}

/// The least common multiple of all denominators, looking inside atoms.
fn denominators(stmts: &[Stmt], acc: u64) -> Result<u64, Error> {
    stmts.iter().try_fold(acc, |acc, s| match &s.kind {
        Kind::Net { node: Node::Rotate { den, .. }, .. } => {
            lcm(acc, *den).ok_or_else(|| Error::new("the common denominator is too large", s.pos))
        }
        Kind::Atom { body, .. } => denominators(body, acc),
        _ => Ok(acc),
    })
}

impl Evaluator {
    pub fn new() -> Self {
        Evaluator {
            net: Net::new(Level::new(1).unwrap()),
            stats: Stats::default(),
            scope: Scope::new(),
            atoms: HashMap::new(),
            labels: HashMap::new(),
            nodes: 0,
            level_fixed: false,
        }
    }

    /// Parse and run a program. On error the evaluator is left as it was.
    pub fn execute_code(&mut self, code: &str) -> Result<String, Error> {
        let stmts = parse(code)?;
        let mut next = self.clone();
        let mut out = String::new();
        next.set_level(&stmts)?;
        for s in &stmts {
            next.execute(s, &mut out)?;
        }
        *self = next;
        Ok(out)
    }

    /// Build the whole net of a program, ignoring its commands, then reduce it
    /// and return a certificate for the Lean checker.
    pub fn certify(code: &str, limit: usize) -> Result<String, Error> {
        let mut e = Evaluator::load(code)?;
        let first = e.net.clone();
        let mut log = Vec::new();
        if !e.reduce(limit, |a| log.push(a)) {
            return Err(Error::new(format!("no normal form within {limit} steps"), Pos { line: 1, col: 1 }));
        }
        Ok(cert::write(&first, &log, &e.net))
    }

    /// Build a program's net without reducing anything.
    pub fn load(code: &str) -> Result<Evaluator, Error> {
        let mut stmts = parse(code)?;
        stmts.retain(|s| {
            matches!(s.kind, Kind::Field(_) | Kind::Net { .. } | Kind::Link(..) | Kind::Atom { .. })
        });
        let mut e = Evaluator::new();
        e.set_level(&stmts)?;
        for s in &stmts {
            e.execute(s, &mut String::new())?;
        }
        Ok(e)
    }

    /// Choose `N` before building anything, so that `Galois(k)` has a fixed meaning.
    fn set_level(&mut self, stmts: &[Stmt]) -> Result<(), Error> {
        let pos = stmts.first().map_or(Pos::default(), |s| s.pos);
        let mut declared = None;
        for s in stmts {
            if let Kind::Field(n) = s.kind {
                if declared.is_some() {
                    return Err(Error::new("the field is declared twice", s.pos));
                }
                declared = Some((n, s.pos));
            }
        }
        let current = self.net.level.get();
        if let Some((n, pos)) = declared {
            let level = Level::new(n)
                .ok_or_else(|| Error::new("the level must be between 1 and 2^32 - 1", pos))?;
            if self.nodes > 0 || self.level_fixed {
                return Err(Error::new("`field` must come before the first `net`", pos));
            }
            self.net.raise_level(level);
            self.level_fixed = true;
            return Ok(());
        }
        let need = denominators(stmts, current)?;
        if need != current && !self.level_fixed {
            let level = Level::new(need)
                .ok_or_else(|| Error::new("the common denominator is too large", pos))?;
            self.net.raise_level(level);
        }
        Ok(())
    }

    fn execute(&mut self, s: &Stmt, out: &mut String) -> Result<(), Error> {
        match &s.kind {
            Kind::Field(n) => writeln!(out, "Working over F1^{n}").unwrap(),
            Kind::Net { name, node } => {
                if self.scope.contains_key(name) {
                    return Err(Error::new(format!("`{name}` is already defined"), s.pos));
                }
                let ports = self.build(name, node, s.pos)?;
                self.scope.insert(name.clone(), ports);
            }
            Kind::Link(a, b) => {
                let scope = std::mem::take(&mut self.scope);
                let r = self.link(&scope, a, b);
                self.scope = scope;
                r?
            }
            Kind::Atom { name, ports, body } => {
                if self.atoms.contains_key(name) {
                    return Err(Error::new(format!("atom `{name}` is already defined"), s.pos));
                }
                // Only earlier atoms may be used, so expansion always ends.
                for t in body {
                    if let Kind::Net { node: Node::Atom(a), .. } = &t.kind
                        && !self.atoms.contains_key(a)
                    {
                        return Err(Error::new(format!("no node or atom is called `{a}`"), t.pos));
                    }
                }
                self.atoms.insert(name.clone(), Atom { ports: ports.clone(), body: body.clone() });
            }
            Kind::Step => {
                let msg = self.step().unwrap_or_else(|| "Already in normal form.".into());
                writeln!(out, "{msg}").unwrap()
            }
            Kind::Eval(limit) => writeln!(out, "{}", self.eval(limit.unwrap_or(DEFAULT_STEP_LIMIT))).unwrap(),
            Kind::Trace => out.push_str(&self.show_trace()),
            Kind::Spectrum => out.push_str(&self.show_spectrum()),
            Kind::Print => out.push_str(&self.show_net()),
        }
        Ok(())
    }

    fn build(&mut self, path: &str, node: &Node, pos: Pos) -> Result<Vec<NameId>, Error> {
        self.nodes += 1;
        let id = self.nodes;
        let level = self.net.level;
        let arity = match node {
            Node::Zero => 1,
            Node::Pair | Node::Fork => 3,
            Node::Rotate { .. } | Node::Galois(_) | Node::Junction => 2,
            Node::Atom(a) => match self.atoms.get(a) {
                Some(t) => t.ports.len(),
                None => return Err(Error::new(format!("no node or atom is called `{a}`"), pos)),
            },
        };
        let p: Vec<NameId> = (0..arity)
            .map(|i| {
                let n = self.net.name(Name::Port(id, i));
                self.labels.insert(n, format!("{path}.{i}"));
                n
            })
            .collect();
        match node {
            Node::Zero => self.net.add_cell(Cell::Zero(p[0])),
            Node::Pair => self.net.add_cell(Cell::Pair(p[0], p[1], p[2])),
            Node::Fork => self.net.add_cell(Cell::Fork(p[0], p[1], p[2])),
            Node::Junction => self.net.add_wire(p[0], p[1], level.id()),
            Node::Rotate { num, den } => {
                let g = level.rotation(*num, *den).ok_or_else(|| {
                    Error::new(format!("R({num}/{den}) is not in F1^{}", level.get()), pos)
                })?;
                self.net.add_wire(p[0], p[1], g)
            }
            Node::Galois(k) => {
                let g = level.galois(*k).ok_or_else(|| {
                    let n = level.get();
                    Error::new(
                        format!("Galois({k}) is not an automorphism of the {n}-th roots of unity: {k} and {n} share a factor"),
                        pos,
                    )
                })?;
                self.level_fixed = true;
                // Entering at the auxiliary port and leaving at the principal one applies `k`.
                self.net.add_wire(p[1], p[0], g)
            }
            Node::Atom(a) => {
                let Atom { ports, body } = self.atoms[a].clone();
                let mut scope: Scope =
                    ports.iter().zip(&p).map(|(n, &id)| (n.clone(), vec![id])).collect();
                for s in &body {
                    match &s.kind {
                        Kind::Net { name, node } => {
                            if scope.contains_key(name) {
                                return Err(Error::new(format!("`{name}` is already defined"), s.pos));
                            }
                            let q = self.build(&format!("{path}/{name}"), node, s.pos)?;
                            scope.insert(name.clone(), q);
                        }
                        Kind::Link(x, y) => {
                            let bare = |q: &Port| ports.contains(&q.name);
                            // A port of the atom has no item of its own until it is linked.
                            for q in [x, y] {
                                if bare(q) && self.net.use_count(scope[&q.name][0]) != 0 {
                                    return Err(Error::new(format!("port `{}` is already connected", q.name), q.pos));
                                }
                            }
                            let (u, v) = (self.resolve(&scope, x, bare(x))?, self.resolve(&scope, y, bare(y))?);
                            self.join(u, v, y.pos)?;
                        }
                        _ => unreachable!("rejected by the parser"),
                    }
                }
                for (n, &q) in ports.iter().zip(&p) {
                    if self.net.use_count(q) == 0 {
                        return Err(Error::new(format!("atom `{a}` never connects its port `{n}`"), pos));
                    }
                }
            }
        }
        Ok(p)
    }

    /// `bare` ports are those an atom exposes, still unused on the inside.
    fn resolve(&self, scope: &Scope, p: &Port, bare: bool) -> Result<NameId, Error> {
        let ports = scope
            .get(&p.name)
            .ok_or_else(|| Error::new(format!("no net is called `{}`", p.name), p.pos))?;
        let i = p.index.unwrap_or(0);
        let n = *ports.get(i).ok_or_else(|| {
            Error::new(format!("`{}` has ports 0 to {}, not {i}", p.name, ports.len() - 1), p.pos)
        })?;
        match self.net.use_count(n) {
            _ if bare => Ok(n),
            1 => Ok(n),
            0 => Err(Error::new(format!("port {}.{i} was consumed by reduction", p.name), p.pos)),
            _ => Err(Error::new(format!("port {}.{i} is already connected", p.name), p.pos)),
        }
    }

    fn link(&mut self, scope: &Scope, a: &Port, b: &Port) -> Result<(), Error> {
        let (x, y) = (self.resolve(scope, a, false)?, self.resolve(scope, b, false)?);
        self.join(x, y, b.pos)
    }

    fn join(&mut self, x: NameId, y: NameId, pos: Pos) -> Result<(), Error> {
        if x == y {
            return Err(Error::new("a port cannot be linked to itself", pos));
        }
        self.net.add_wire(x, y, self.net.level.id());
        Ok(())
    }

    /// Apply one rule, preferring interactions to wire fusion.
    pub fn step(&mut self) -> Option<String> {
        let r = *self.net.redexes().first()?;
        let a = self.net.reduce(r);
        self.stats.count(&a);
        Some(match a {
            Action::Meet(a, b, g) => format!(
                "Step {}: {} {} meets {} {} across {}",
                self.stats.total(), a.kind(), self.label(a.principal()),
                b.kind(), self.label(b.principal()), self.net.level.show(g),
            ),
            Action::Fuse(x, y, z, ..) => format!(
                "Step {}: wires {} – {} – {} fuse",
                self.stats.total(), self.label(x), self.label(y), self.label(z),
            ),
        })
    }

    /// Reduce up to `limit` steps. `true` means a normal form was reached.
    pub fn reduce(&mut self, limit: usize, mut log: impl FnMut(Action)) -> bool {
        for _ in 0..limit {
            let Some(r) = self.net.next_redex() else { return true };
            let a = self.net.reduce(r);
            self.stats.count(&a);
            log(a);
        }
        self.net.redexes().is_empty()
    }

    /// Reduce with a caller-chosen strategy, to test that the choice is irrelevant.
    pub fn reduce_by(&mut self, limit: usize, mut choose: impl FnMut(&[Redex]) -> usize) -> bool {
        for _ in 0..limit {
            let rs = self.net.redexes();
            if rs.is_empty() {
                return true;
            }
            let a = self.net.reduce(rs[choose(&rs)]);
            self.stats.count(&a);
        }
        self.net.redexes().is_empty()
    }

    pub fn eval(&mut self, limit: usize) -> String {
        let before = self.stats;
        let done = self.reduce(limit, |_| {});
        let (m, f) = (self.stats.meets - before.meets, self.stats.fuses - before.fuses);
        if done {
            format!("Normal form after {} steps ({m} interactions, {f} wire fusions).", m + f)
        } else {
            format!("Stopped after {} steps; not yet in normal form.", m + f)
        }
    }

    fn label(&self, n: NameId) -> String {
        self.labels.get(&n).cloned().unwrap_or_else(|| format!("#{n}"))
    }

    pub fn show_net(&self) -> String {
        let l = self.net.level;
        let mut s = format!("net over F1^{}\n", l.get());
        for c in self.net.cells() {
            let ns: Vec<String> = c.names().into_iter().map(|n| self.label(n)).collect();
            writeln!(s, "  {:<4} {}", c.kind(), ns.join(", ")).unwrap();
        }
        for w in self.net.wires() {
            let g = self.net.visible_label(w);
            if g == l.id() {
                writeln!(s, "  wire {} — {}", self.label(w.x), self.label(w.y)).unwrap();
            } else {
                writeln!(s, "  wire {} —[{}]→ {}", self.label(w.x), l.show(g), self.label(w.y)).unwrap();
            }
        }
        for &g in &self.net.loops {
            writeln!(s, "  loop [{}]", l.show(g)).unwrap();
        }
        if s.lines().count() == 1 {
            s.push_str("  (empty)\n");
        }
        s
    }

    pub fn show_trace(&self) -> String {
        let l = self.net.level;
        let mut s = String::from("strands\n");
        for (path, g, closed) in self.net.strands() {
            let names: Vec<String> = path.iter().map(|&n| self.label(n)).collect();
            let g = if closed { l.loop_class(g) } else { g };
            let kind = if closed { "loop" } else { "path" };
            writeln!(s, "  {kind} {}  holonomy {}", names.join(" → "), l.show(g)).unwrap();
        }
        for &g in &self.net.loops {
            writeln!(s, "  loop (closed)  holonomy {}", l.show(g)).unwrap();
        }
        s
    }

    pub fn show_spectrum(&self) -> String {
        let l = self.net.level;
        let count = |k: &str| self.net.cells().filter(|c| c.kind() == k).count();
        let mut hol: Vec<String> = self
            .net
            .strands()
            .into_iter()
            .filter(|s| s.2)
            .map(|s| l.show(l.loop_class(s.1)))
            .chain(self.net.loops.iter().map(|&g| l.show(g)))
            .collect();
        hol.sort();
        format!(
            "spectrum over F1^{}\n  cells   {} Zero, {} Pair, {} Fork\n  wires   {}\n  redexes {}\n  loops   {}\n",
            l.get(), count("Zero"), count("Pair"), count("Fork"),
            self.net.wires().count(), self.net.redexes().len(),
            if hol.is_empty() { "none".into() } else { hol.join(", ") },
        )
    }
}
