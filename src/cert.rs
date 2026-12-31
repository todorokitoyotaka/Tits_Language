//! Reduction certificates for `lean/Main.lean`.

use crate::net::{Action, Cell, Name, Net};
use crate::phase::Phase;
use std::fmt::Write;

fn cell(c: Cell) -> String {
    let ns: Vec<String> = c.names().iter().map(|n| n.to_string()).collect();
    format!("{} {}", c.kind().to_lowercase(), ns.join(" "))
}
fn phase(g: Phase) -> String {
    format!("{} {}", g.rot, g.gal)
}
fn items(net: &Net, out: &mut String) {
    for c in net.cells() {
        writeln!(out, "{}", cell(c)).unwrap();
    }
    for w in net.wires() {
        writeln!(out, "wire {} {} {}", w.x, w.y, phase(w.label)).unwrap();
    }
    for &l in &net.loops {
        writeln!(out, "loop {}", phase(l)).unwrap();
    }
}

/// `last` must come from `first` by `actions`, so its name table extends `first`'s.
pub fn write(first: &Net, actions: &[Action], last: &Net) -> String {
    let mut s = format!("tits-certificate 1 {}\n", first.level.get());
    for n in &last.names {
        match n {
            Name::Port(a, b) => writeln!(s, "port {a} {b}").unwrap(),
            Name::New(p, q, k) => writeln!(s, "new {p} {q} {k}").unwrap(),
        }
    }
    s.push_str("init\n");
    items(first, &mut s);
    s.push_str("steps\n");
    for a in actions {
        match *a {
            Action::Meet(a, b, g) => writeln!(s, "meet {} {} {}", cell(a), cell(b), phase(g)),
            Action::Fuse(x, y, z, g, h) => {
                writeln!(s, "fuse {x} {y} {z} {} {}", phase(g), phase(h))
            }
        }
        .unwrap();
    }
    s.push_str("final\n");
    items(last, &mut s);
    s.push_str("end\n");
    s
}
