//! Wire labels: the group `mu_N x| Gal(mu_N)`, i.e. the maps `x -> rot + gal * x` on `Z/N`.
//! Mirrors `lean/Tits/Phase.lean`.

pub fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub fn lcm(a: u64, b: u64) -> Option<u64> {
    (a / gcd(a, b)).checked_mul(b)
}

/// The root-of-unity level `N` of `F1^N`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Level(u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Phase {
    pub rot: u64,
    pub gal: u64,
}

impl Level {
    /// Levels stay below 2^32 so that products fit in a `u64`.
    pub fn new(n: u64) -> Option<Level> {
        (1..=u32::MAX as u64).contains(&n).then_some(Level(n))
    }
    pub fn get(self) -> u64 {
        self.0
    }
    pub fn id(self) -> Phase {
        Phase { rot: 0, gal: 1 % self.0 }
    }
    /// `R(num/den)`; `None` if the angle is not a multiple of `1/N`.
    pub fn rotation(self, num: i64, den: u64) -> Option<Phase> {
        let n = self.0 as i128;
        let top = num as i128 * n;
        (top % den as i128 == 0).then(|| Phase {
            rot: (top / den as i128).rem_euclid(n) as u64,
            ..self.id()
        })
    }
    /// `Galois(k)`; `None` if `k` is not invertible modulo `N`.
    pub fn galois(self, k: u64) -> Option<Phase> {
        (gcd(k, self.0) == 1).then_some(Phase { rot: 0, gal: k % self.0 })
    }
    pub fn mul(self, g: Phase, h: Phase) -> Phase {
        Phase {
            rot: (g.rot + g.gal * h.rot % self.0) % self.0,
            gal: g.gal * h.gal % self.0,
        }
    }
    fn unit_inverse(self, u: u64) -> u64 {
        let (mut r0, mut r1) = (self.0 as i64, u as i64);
        let (mut t0, mut t1) = (0i64, 1i64);
        while r1 != 0 {
            let q = r0 / r1;
            (r0, r1) = (r1, r0 - q * r1);
            (t0, t1) = (t1, t0 - q * t1);
        }
        t0.rem_euclid(self.0 as i64) as u64
    }
    /// The same wire read from the other end.
    pub fn flip(self, g: Phase) -> Phase {
        let inv = self.unit_inverse(g.gal);
        Phase { rot: inv * g.rot % self.0, gal: inv }
    }
    /// Representative of a loop's holonomy, which is defined only up to
    /// conjugation (no base point) and `flip` (no direction).
    pub fn loop_class(self, g: Phase) -> Phase {
        let m = gcd((g.gal + self.0 - 1) % self.0, self.0);
        Phase {
            rot: gcd(g.rot, m) % m,
            gal: g.gal.min(self.unit_inverse(g.gal)),
        }
    }
    pub fn show(self, g: Phase) -> String {
        let r = (g.rot != 0).then(|| {
            let d = gcd(g.rot, self.0);
            format!("R({}/{})", g.rot / d, self.0 / d)
        });
        let u = (g.gal != self.id().gal).then(|| format!("Galois({})", g.gal));
        match (r, u) {
            (Some(r), Some(u)) => format!("{r}·{u}"),
            (Some(s), None) | (None, Some(s)) => s,
            (None, None) => "1".into(),
        }
    }
}
