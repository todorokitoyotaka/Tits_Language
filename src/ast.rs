use std::fmt;

/// 位相（Phase / 回転角）。一元体 $\mathbb{F}_1$ 上の1のn乗根 (Roots of Unity / $\mathbb{Z}/N\mathbb{Z}$)
/// または有理数倍の回転角 $\theta = 2\pi \times (num / den)$ を表す。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Phase {
    pub num: i32,
    pub den: u32,
}

impl Phase {
    pub fn zero() -> Self {
        Phase { num: 0, den: 1 }
    }

    pub fn new(num: i32, den: u32) -> Self {
        assert!(den > 0, "Denominator must be positive");
        let g = gcd(num.abs() as u32, den);
        Phase {
            num: num / (g as i32),
            den: den / g,
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        let num = self.num * (rhs.den as i32) + rhs.num * (self.den as i32);
        let den = self.den * rhs.den;
        Phase::new(num, den)
    }

    pub fn mul_scalar(self, k: i32) -> Self {
        Phase::new(self.num * k, self.den)
    }

    pub fn is_zero(&self) -> bool {
        self.num % (self.den as i32) == 0
    }
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    if a == 0 { 1 } else { a }
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// 一元体プログラミング言語におけるノードの種類 (Node Types)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NodeType {
    /// 基点 / 原点 (Origin node in Pointed Set)
    Zero,
    /// 位相回転ノード (Phase rotation node)
    Rotate(Phase),
    /// 相互作用対 (Interaction Pair node)
    Pair,
    /// 線形分岐 (Linear Fork / Duplication node)
    Fork,
    /// ガロア対称性ひねり (Galois Twist / Automorphism node)
    GaloisTwist(u32),
    /// ワイヤー接合・パッシングノード (Wire Junction)
    Junction,
    /// ユーザー定義アトム
    Custom(String),
}

impl fmt::Display for NodeType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NodeType::Zero => write!(f, "Zero"),
            NodeType::Rotate(p) => write!(f, "R({})", p),
            NodeType::Pair => write!(f, "Pair"),
            NodeType::Fork => write!(f, "Fork"),
            NodeType::GaloisTwist(k) => write!(f, "Galois({})", k),
            NodeType::Junction => write!(f, "Junction"),
            NodeType::Custom(s) => write!(f, "Atom({})", s),
        }
    }
}

/// ノードのアリティ（ポート数）と主ポート (Principal Port)
impl NodeType {
    pub fn arity(&self) -> usize {
        match self {
            NodeType::Zero => 1,          // Port 0: Principal
            NodeType::Rotate(_) => 2,     // Port 0: Principal in, Port 1: out
            NodeType::Pair => 3,       // Port 0: Principal, Port 1 & 2: Aux
            NodeType::Fork => 3,       // Port 0: Principal, Port 1 & 2: Aux
            NodeType::GaloisTwist(_) => 2, // Port 0: Principal, Port 1: Aux
            NodeType::Junction => 2,   // Port 0 & 1
            NodeType::Custom(_) => 3,
        }
    }

    /// 主ポート (Principal Port) のインデックス
    pub fn principal_port(&self) -> usize {
        0
    }
}

pub type NodeId = usize;
pub type PortId = usize;

/// ASTのステートメント (文)
#[derive(Debug, Clone, PartialEq)]
pub enum Statement {
    /// ノードの宣言 `net x = Zero;` または `net r = R(1/2);`
    DefineNet { name: String, node_type: NodeType },
    /// ワイヤー接続 `link a.0 ~ b.1;` または `link a ~ b;`
    Link {
        from_name: String,
        from_port: Option<PortId>,
        to_name: String,
        to_port: Option<PortId>,
    },
    /// アトム（複合ノード）の定義
    DefineAtom {
        name: String,
        ports: Vec<String>,
        links: Vec<(String, Option<PortId>, String, Option<PortId>)>,
    },
    /// 1ステップ簡約 `step;`
    Step,
    /// 完全簡約 `eval;`
    Eval,
    /// 一筆書き（Gray Code / Hamiltonian Walk）スキャン `trace;`
    Trace,
    /// 位相スペクトル解析 `spectrum;`
    Spectrum,
    /// ネット構造のプリント `print;`
    Print,
}
