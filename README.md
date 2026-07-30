# Tits 🌌

> **"Conjuring computation geometrically out of ultimate structurelessness — an origin, a phase, and Galois symmetry."**

`Tits` is an experimental programming language designed around the mathematics of the **field with one element $\mathbb{F}_1$**, **pointed sets**, the **Cantor geometry of $p$-adic space**, and **linear interaction nets**. The name honors Jacques Tits, credited with originating the $\mathbb{F}_1$ idea.

Rather than the category of sets $\mathbf{Set}$ or classical lambda calculus / SKI combinators (which duplicate and discard data implicitly), computation here proceeds through an **origin (basepoint `Zero`)**, **phase rotation by roots of unity (`R(k/n)`)**, **Galois automorphisms (`Galois(k)`)**, and the **geometric untangling of wires (a one-stroke / Gray-code walk)**.

> ⚠️ This is an experimental implementation. The rewriting rules in `src/rules.rs` still have unimplemented commutation cases (e.g. `Pair`/`Fork` meeting `Rotate`/`GaloisTwist`). The gaps are left in on purpose — if this interests you, patches welcome.

---

## 🚀 Quick Start

### 1. Build and test

```bash
# Build
cargo build --release

# Run unit tests
cargo test
```

### 2. Play in the interactive REPL

```bash
cargo run -- repl
```

Example REPL session:
```tits
tits> net z = Zero;
tits> net r1 = R(1/4);
tits> net r2 = R(3/4);
tits> link r1 ~ r2;
tits> :p              // print the net graph
tits> :spectrum       // phase-spectrum analysis
tits> :trace          // Gray-code one-stroke trace
tits> eval;           // reduce to normal form (Phase Fusion)
tits> :p
```

---

## 📜 Running the sample programs

Try the scripts under `examples/` from the command line:

```bash
# 1. Run a script
cargo run -- run examples/galois_orbit.f1

# 2. Gray Code Hamiltonian Walk trace
cargo run -- trace examples/galois_orbit.f1

# 3. F1 phase spectrum analysis
cargo run -- spectrum examples/galois_orbit.f1

# 4. Show the interaction net's topology graph
cargo run -- graph examples/pair_interaction.f1
```

---

## 📐 Syntax overview

```tits
// Node definitions
net z0 = Zero;             // origin
net r1 = R(1/6);           // phase rotation 2π × (1/6)
net r2 = R(2/6);           // phase rotation 2π × (2/6)
net g  = Galois(5);        // Galois operator (k=5)
net p1 = Pair;             // interaction pair

// Wiring
link r1.0 ~ r2.0;          // connect principal ports (0)
link z0 ~ g;                // link defaults to each node's principal port

// Execution / analysis commands
print;                     // print the net graph
spectrum;                  // phase spectrum analysis
trace;                     // one-stroke scan
step;                      // one reduction step
eval;                      // reduce fully to normal form
```

---

## 🌀 Mathematical background and rewrite rules

| Rule | Notation / geometric meaning | Result / effect |
| :--- | :--- | :--- |
| **Phase Fusion** | `R(a) ~ R(b)` | Both nodes merge into `R(a + b)` (if the combined phase is 0, the wire connects directly) |
| **Zero Invariance** | `Zero ~ R(a)` | The origin is invariant under any rotation; `Zero` survives, the rotation node vanishes |
| **Zero Annihilation** | `Zero ~ Zero` | Two origins collide and annihilate completely |
| **Decomposition** | `Pair ~ Pair` | The interaction pair resolves; the two Aux ports connect directly (Reidemeister move I) |
| **Galois Action** | `Galois(k) ~ R(θ)` | The absolute Galois operator raises/multiplies the phase: `R(k * θ)` |

Any other combination of principal ports (e.g. `Pair ~ Rotate`) currently has no rule and reduction simply stops (`NoRuleMatched`).

---

## 📂 Project structure

- `src/ast.rs`: phases, node types, AST
- `src/net.rs`: the geometric interaction net & Gray-code walk
- `src/rules.rs`: the $\mathbb{F}_1$ rewrite rule set
- `src/parser.rs`: lexer & parser
- `src/engine.rs`: the evaluator/reduction engine & F1 spectrum analysis
- `src/repl.rs`: the REPL shell
- `examples/`: sample `.f1` programs

Have fun! 🚀✨

---

# 日本語

`Tits`（一元体プログラミング言語）は、現代数学における **一元体 $\mathbb{F}_1$**、**基点付き集合（Pointed Sets）**、**$p$進空間のカントール幾何学**、および **線形相互作用ネット（Interaction Nets）** の考察に基づき設計・実装された実験的プログラミング言語です。名前は一元体幾何学の着想源となったジャック・ティッツ（Jacques Tits）に由来します。

集合圏 $\mathbf{Set}$ や従来のラムダ計算 / SKIコンビネータ（データの複製や消去）を超え、**原点（基点 `Zero`）**、**1の$n$乗根の位相回転（`R(k/n)`）**、**ガロア自同型（`Galois(k)`）**、および **幾何学的ワイヤーの解き（一筆書き / グレイコード走査）** によって計算が進行します。

> ⚠️ 実験的実装のため、書き換えルール（`src/rules.rs`）には未実装の交換規則（例: `Pair`/`Fork` が `Rotate`/`GaloisTwist` と衝突するケース）が残っています。穴は意図的に開けたままにしてあるので、興味のある方はぜひ埋めてください。

## 🚀 クイックスタート

```bash
# ビルド
cargo build --release

# ユニットテストの実行
cargo test

# 対話型 REPL シェル
cargo run -- repl
```

REPL シェル内での操作例：
```tits
tits> net z = Zero;
tits> net r1 = R(1/4);
tits> net r2 = R(3/4);
tits> link r1 ~ r2;
tits> :p              // ネットグラフの表示
tits> :spectrum       // 位相スペクトル解析
tits> :trace          // グレイコード一筆書きトレース
tits> eval;           // 簡約実行 (Phase Fusion)
tits> :p
```

## 📜 サンプルプログラムの実行

```bash
# 1. スクリプトの実行
cargo run -- run examples/galois_orbit.f1

# 2. 一筆書き (Gray Code Hamiltonian Walk) トレース
cargo run -- trace examples/galois_orbit.f1

# 3. 一元体位相スペクトル解析
cargo run -- spectrum examples/galois_orbit.f1

# 4. 相互作用ネットのトポロジーグラフ表示
cargo run -- graph examples/pair_interaction.f1
```

## 📐 言語構文

```tits
// ノードの定義
net z0 = Zero;             // 基点 (Origin)
net r1 = R(1/6);           // 位相回転角 2π × (1/6)
net r2 = R(2/6);           // 位相回転角 2π × (2/6)
net g  = Galois(5);        // ガロア作用素 (k=5)
net p1 = Pair;             // 相互作用対 (Interaction Pair)

// ワイヤーの結合 (Link)
link r1.0 ~ r2.0;          // 主ポート (0) 同士の接続
link z0 ~ g;               // ノードの自動主ポート接続

// 実行・解析コマンド
print;                     // ネットグラフのプリント
spectrum;                  // 位相スペクトル解析
trace;                     // 一筆書きスキャン
step;                      // 1ステップ簡約
eval;                      // 正規形まで完全簡約
```

## 🌀 数学的背景と書き換えルール

| 簡約ルール | 記法・幾何学的意味 | 計算結果 / 効果 |
| :--- | :--- | :--- |
| **位相合成 (Phase Fusion)** | `R(a) ~ R(b)` | 両ノードが合体し `R(a + b)` ノードへ（位相が 0 になればワイヤー直結） |
| **原点普遍性 (Zero Invariance)** | `Zero ~ R(a)` | 原点は任意の回転で不変。`Zero` ノードが残り回転ノードは消滅 |
| **原点消滅 (Zero Annihilation)** | `Zero ~ Zero` | 原点同士が打つかり完全消滅 |
| **対の解き (Decomposition)** | `Pair ~ Pair` | 相互作用対の解消。Aux ポート同士が直結（ライデマイスター移動 I） |
| **ガロア作用素 (Galois Action)** | `Galois(k) ~ R(θ)` | 絶対ガロア作用素による位相の冪乗・乗算 `R(k * θ)` |

上記以外の主ポート同士の組み合わせ（例: `Pair ~ Rotate`）は現状 `NoRuleMatched` として簡約が止まります。

## 📂 プロジェクト構造

- `src/ast.rs`: 位相、ノード種別、AST
- `src/net.rs`: 幾何学的相互作用ネット & グレイコード走査
- `src/rules.rs`: 一元体書き換えルール群
- `src/parser.rs`: 字句解析・パーサー
- `src/engine.rs`: Evaluator 簡約エンジン & F1 スペクトル解析
- `src/repl.rs`: REPL シェル
- `examples/`: サンプル `.f1` プログラム

いってらっしゃいませ！存分にお楽しみください 🚀✨
