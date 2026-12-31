//! Nets and their two rules. Mirrors `lean/Tits/Net.lean`.

use crate::phase::{Level, Phase};
use std::collections::{BTreeMap, HashMap, VecDeque};

pub type NameId = usize;
type Id = usize;

/// `Port` is written in the source; `New(p, q, k)` is made when the cells with
/// principal ports `p` (Pair) and `q` (Fork) commute.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Name {
    Port(usize, usize),
    New(NameId, NameId, u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cell {
    Zero(NameId),
    Pair(NameId, NameId, NameId),
    Fork(NameId, NameId, NameId),
}

impl Cell {
    pub fn principal(self) -> NameId {
        match self {
            Cell::Zero(p) | Cell::Pair(p, ..) | Cell::Fork(p, ..) => p,
        }
    }
    pub fn names(self) -> Vec<NameId> {
        match self {
            Cell::Zero(p) => vec![p],
            Cell::Pair(p, a, b) | Cell::Fork(p, a, b) => vec![p, a, b],
        }
    }
    pub fn kind(self) -> &'static str {
        match self {
            Cell::Zero(..) => "Zero",
            Cell::Pair(..) => "Pair",
            Cell::Fork(..) => "Fork",
        }
    }
}

/// Reading from `x` to `y` gives `label`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Wire {
    pub x: NameId,
    pub y: NameId,
    pub label: Phase,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Use {
    Cell(Id),
    Wire(Id),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Redex {
    Meet(Id),
    Fuse(NameId),
}

/// A rule instance, in the form the Lean checker replays.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    Meet(Cell, Cell, Phase),
    Fuse(NameId, NameId, NameId, Phase, Phase),
}

#[derive(Debug, Clone)]
pub struct Net {
    pub level: Level,
    pub names: Vec<Name>,
    cells: BTreeMap<Id, Cell>,
    wires: BTreeMap<Id, Wire>,
    pub loops: Vec<Phase>,
    uses: HashMap<NameId, Vec<Use>>,
    agenda: VecDeque<NameId>,
    next: Id,
}

impl Net {
    pub fn new(level: Level) -> Self {
        Net {
            level,
            names: Vec::new(),
            cells: BTreeMap::new(),
            wires: BTreeMap::new(),
            loops: Vec::new(),
            uses: HashMap::new(),
            agenda: VecDeque::new(),
            next: 0,
        }
    }

    pub fn cells(&self) -> impl Iterator<Item = Cell> + '_ {
        self.cells.values().copied()
    }
    pub fn wires(&self) -> impl Iterator<Item = Wire> + '_ {
        self.wires.values().copied()
    }

    /// Move to a multiple of the current level. Only sound while no Galois
    /// label is present, since units do not lift canonically.
    pub fn raise_level(&mut self, level: Level) {
        let f = level.get() / self.level.get();
        let lift = |g: &mut Phase| *g = Phase { rot: g.rot * f, ..level.id() };
        self.wires.values_mut().for_each(|w| lift(&mut w.label));
        self.loops.iter_mut().for_each(lift);
        for l in &mut self.loops {
            *l = level.loop_class(*l);
        }
        self.level = level;
    }

    pub fn name(&mut self, n: Name) -> NameId {
        self.names.push(n);
        self.names.len() - 1
    }

    /// How many items use this name: 1 is a free end, 2 is connected, 0 is gone.
    pub fn use_count(&self, n: NameId) -> usize {
        self.uses.get(&n).map_or(0, Vec::len)
    }

    fn attach(&mut self, names: &[NameId], u: Use) {
        for &n in names {
            self.uses.entry(n).or_default().push(u);
            self.agenda.push_back(n);
        }
    }

    fn detach(&mut self, names: &[NameId], u: Use) {
        for n in names {
            if let Some(v) = self.uses.get_mut(n) {
                if let Some(i) = v.iter().position(|&w| w == u) {
                    v.swap_remove(i);
                }
                if v.is_empty() {
                    self.uses.remove(n);
                }
            }
        }
    }

    pub fn add_cell(&mut self, c: Cell) {
        self.next += 1;
        self.cells.insert(self.next, c);
        self.attach(&c.names(), Use::Cell(self.next));
    }

    pub fn add_wire(&mut self, x: NameId, y: NameId, label: Phase) {
        self.next += 1;
        self.wires.insert(self.next, Wire { x, y, label });
        self.attach(&[x, y], Use::Wire(self.next));
    }

    fn take_cell(&mut self, id: Id) -> Cell {
        let c = self.cells.remove(&id).expect("live cell");
        self.detach(&c.names(), Use::Cell(id));
        c
    }

    fn take_wire(&mut self, id: Id) -> Wire {
        let w = self.wires.remove(&id).expect("live wire");
        self.detach(&[w.x, w.y], Use::Wire(id));
        w
    }

    /// The cell whose principal port is `n`.
    fn cell_at(&self, n: NameId) -> Option<Id> {
        self.uses.get(&n)?.iter().find_map(|u| match u {
            Use::Cell(c) if self.cells[c].principal() == n => Some(*c),
            _ => None,
        })
    }

    fn redex_at(&self, n: NameId) -> Option<Redex> {
        match self.uses.get(&n)?.as_slice() {
            [Use::Wire(a), Use::Wire(b)] if a != b => Some(Redex::Fuse(n)),
            [Use::Cell(_), Use::Wire(w)] | [Use::Wire(w), Use::Cell(_)] => {
                let v = self.wires[w];
                (self.cell_at(v.x).is_some() && self.cell_at(v.y).is_some())
                    .then_some(Redex::Meet(*w))
            }
            _ => None,
        }
    }

    /// Every redex: interactions first, in a fixed order.
    pub fn redexes(&self) -> Vec<Redex> {
        let mut out: Vec<Redex> = self
            .wires
            .iter()
            .filter(|(_, w)| self.cell_at(w.x).is_some() && self.cell_at(w.y).is_some())
            .map(|(&id, _)| Redex::Meet(id))
            .collect();
        let mut names: Vec<NameId> = self.uses.keys().copied().collect();
        names.sort_unstable();
        out.extend(
            names.into_iter().filter_map(|n| self.redex_at(n)).filter(|r| matches!(r, Redex::Fuse(_))),
        );
        out
    }

    /// Some redex, in amortised constant time.
    pub fn next_redex(&mut self) -> Option<Redex> {
        while let Some(n) = self.agenda.pop_front() {
            if let Some(r) = self.redex_at(n) {
                return Some(r);
            }
        }
        None
    }

    pub fn reduce(&mut self, r: Redex) -> Action {
        match r {
            Redex::Meet(w) => {
                let Wire { x, y, label } = self.take_wire(w);
                let a = self.cell_at(x).expect("cell at active wire");
                let b = self.cell_at(y).expect("cell at active wire");
                let (a, b) = (self.take_cell(a), self.take_cell(b));
                self.meet(a, b, label);
                Action::Meet(a, b, label)
            }
            Redex::Fuse(y) => {
                let ids: Vec<Id> = self.uses[&y]
                    .iter()
                    .map(|u| match u {
                        Use::Wire(w) => *w,
                        Use::Cell(_) => unreachable!("fusion joins two wires"),
                    })
                    .collect();
                let (v, w) = (self.take_wire(ids[0]), self.take_wire(ids[1]));
                let l = self.level;
                let (x, g) = if v.y == y { (v.x, v.label) } else { (v.y, l.flip(v.label)) };
                let (z, h) = if w.x == y { (w.y, w.label) } else { (w.x, l.flip(w.label)) };
                let gh = l.mul(g, h);
                if x == z {
                    self.loops.push(l.loop_class(gh));
                } else {
                    self.add_wire(x, z, gh);
                }
                Action::Fuse(x, y, z, g, h)
            }
        }
    }

    fn meet(&mut self, a: Cell, b: Cell, g: Phase) {
        use Cell::*;
        match (a, b) {
            (Zero(_), Zero(_)) => {}
            (Zero(_), Pair(_, x, y) | Fork(_, x, y)) | (Pair(_, x, y) | Fork(_, x, y), Zero(_)) => {
                self.add_cell(Zero(x));
                self.add_cell(Zero(y));
            }
            (Pair(_, a, b), Pair(_, c, d)) | (Fork(_, a, b), Fork(_, c, d)) => {
                self.add_wire(a, c, g);
                self.add_wire(b, d, g);
            }
            (Pair(p, a, b), Fork(q, c, d)) => self.commute((p, a, b), (q, c, d), g),
            (Fork(q, c, d), Pair(p, a, b)) => {
                let g = self.level.flip(g);
                self.commute((p, a, b), (q, c, d), g)
            }
        }
    }

    fn commute(
        &mut self,
        (p, a, b): (NameId, NameId, NameId),
        (q, c, d): (NameId, NameId, NameId),
        g: Phase,
    ) {
        let n: Vec<NameId> = (0..8).map(|k| self.name(Name::New(p, q, k))).collect();
        self.add_cell(Cell::Fork(a, n[0], n[1]));
        self.add_cell(Cell::Fork(b, n[2], n[3]));
        self.add_cell(Cell::Pair(c, n[4], n[5]));
        self.add_cell(Cell::Pair(d, n[6], n[7]));
        for (i, j) in [(0, 4), (1, 6), (2, 5), (3, 7)] {
            self.add_wire(n[i], n[j], g);
        }
    }

    /// `Zero` is fixed by every label, so a wire ending in `Zero` shows none.
    pub fn visible_label(&self, w: Wire) -> Phase {
        let zero = |n| self.cell_at(n).is_some_and(|c| matches!(self.cells[&c], Cell::Zero(_)));
        if zero(w.x) || zero(w.y) { self.level.id() } else { w.label }
    }

    fn structural(&self, n: NameId) -> String {
        match self.names[n] {
            Name::Port(a, b) => format!("{a}.{b}"),
            Name::New(p, q, k) => format!("({}*{}){k}", self.structural(p), self.structural(q)),
        }
    }

    /// The net as a sorted list of items, independent of how it was reached.
    /// Two runs give the same list exactly when Lean calls the nets equal.
    pub fn canonical(&self) -> Vec<String> {
        let mut v: Vec<String> = Vec::new();
        for c in self.cells() {
            let ns: Vec<String> = c.names().into_iter().map(|n| self.structural(n)).collect();
            v.push(format!("{} {}", c.kind(), ns.join(" ")));
        }
        for w in self.wires() {
            let (x, y) = (self.structural(w.x), self.structural(w.y));
            let (x, y, g) = if x <= y { (x, y, w.label) } else { (y, x, self.level.flip(w.label)) };
            v.push(format!("wire {x} {y} {} {}", g.rot, g.gal));
        }
        for l in &self.loops {
            v.push(format!("loop {} {}", l.rot, l.gal));
        }
        v.sort();
        v
    }

    /// Maximal chains of wires: the names met on the way, the label read along
    /// the chain, and whether it closes up.
    pub fn strands(&self) -> Vec<(Vec<NameId>, Phase, bool)> {
        let wires_at = |n: NameId| -> Vec<Id> {
            self.uses[&n].iter().filter_map(|u| if let Use::Wire(w) = u { Some(*w) } else { None }).collect()
        };
        let mut seen = std::collections::HashSet::new();
        let mut out = Vec::new();
        let mut names: Vec<NameId> = self.wires().flat_map(|w| [w.x, w.y]).collect();
        // Chains start at their ends; whatever is left over is closed.
        names.sort_unstable_by_key(|&n| (wires_at(n).len(), n));
        for start in names {
            let (mut at, mut path, mut acc) = (start, vec![start], self.level.id());
            while let Some(id) = wires_at(at).into_iter().find(|w| !seen.contains(w)) {
                seen.insert(id);
                let w = self.wires[&id];
                let (to, g) =
                    if w.x == at { (w.y, w.label) } else { (w.x, self.level.flip(w.label)) };
                acc = self.level.mul(acc, g);
                at = to;
                path.push(at);
            }
            if path.len() > 1 {
                out.push((path, acc, at == start));
            }
        }
        out
    }
}
