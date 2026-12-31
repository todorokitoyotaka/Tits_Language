# Tits

`Tits` is an experimental programming language about the **field with one element** $\mathbb{F}_1$ and **interaction nets**. It is named after Jacques Tits, who first suggested $\mathbb{F}_1$.

A program is a net of cells joined by wires. Each wire carries an element of $\mu_N \rtimes \mathrm{Gal}$: a rotation by a root of unity followed by a Galois automorphism. `eval` rewrites the net to its normal form.

**The order of rewriting never matters, and this is proved in Lean 4.** Every reduction that ends gives the same net after the same number of steps. `tits certify` writes a log of a reduction that Lean replays and checks.

[日本語](#日本語)

## Quick start

```bash
cargo run -- run examples/copy.f1
cargo run -- repl
cargo test
```

```tits
field F1^12;               // optional; otherwise the common denominator is used

net r = R(1/12);           // rotation: ports r.0, r.1
net g = Galois(5);         // ζ ↦ ζ⁵, read from g.1 to g.0
net p = Pair;              // ports p.0 (principal), p.1, p.2
net f = Fork;              // same ports; copies what it meets
net z = Zero;              // the basepoint; erases what it meets

link p.0 ~ r.0;            // `link p ~ r` means the same
link r.1 ~ f.0;

atom turn(a, b) {          // reusable subnet with ports turn.0, turn.1
    net s = R(1/4);
    link a ~ s.0;
    link s.1 ~ b;
}
net t = turn;

print; step; eval; trace; spectrum;   // `eval 100;` sets a step limit
```

| Command | Effect |
|---|---|
| `tits run FILE` | run a program |
| `tits check FILE` | build the net without reducing it |
| `tits graph / trace / spectrum FILE` | run, then print the net / its strands / its invariants |
| `tits certify FILE` | reduce the whole net and print a certificate |

Mistakes are reported with their position:

```
error: Galois(2) is not an automorphism of the 6-th roots of unity: 2 and 6 share a factor
 --> demo.f1:1:1
  |
1 | net g = Galois(2); net r = R(1/6);
  | ^
```

## Rules

A label $g=(r,u)$ is the map $x\mapsto r+ux$ on $\mathbb{Z}/N\cong\mu_N$. A wire read backwards carries $\sigma(g)=(u^{-1}r,\,u^{-1})$.

| Meeting | Result |
|---|---|
| wire $g$, wire $h$ | wire $gh$, or a loop if the ends meet |
| `R(a) ~ R(b)` | `R(a+b)` |
| `Galois(k) ~ R(θ)` | `R(kθ)·Galois(k)` |
| `Zero ~ Zero` | nothing |
| `Zero ~ Pair`, `Zero ~ Fork` | two `Zero`s |
| `Pair –g– Pair`, `Fork –g– Fork` | two wires, each labelled $g$ |
| `Pair –g– Fork` | two `Fork`s and two `Pair`s, with $g$ on all four inner wires |

The second and third rows are cases of the first. `Zero` is fixed by every label, so a wire ending in `Zero` shows none. A loop is known only up to conjugation and direction.

## What Lean proves

The proofs are in [`lean/`](lean/), use Mathlib and [CSLib](https://github.com/leanprover/cslib) 4.37.1, and contain no `sorry`.

| Theorem | Statement |
|---|---|
| `Tits.diamond` | two different steps from a net are joined by one more step on each side |
| `Tits.normal_unique` | the normal form is unique, and so is the number of steps to it |
| `Tits.check_sound` | an accepted certificate proves its final net is that normal form |
| `Tits.Phase.act_mul`, `act_faithful` | labels act faithfully on the pointed set $\mu_N\cup\{0\}$ |

The first two hold for labels in any group with an involutive anti-automorphism.

```bash
cd lean && lake exe cache get && lake build && cd ..   # downloads Mathlib, about 8 GB on disk
./scripts/verify.sh
```

**Not proved:** the Rust program itself. Certificates check its individual runs, but not that the parser built the net you meant. Tests also reduce 3,000 random nets in random orders. Nets need not terminate; `eval` stops at 1,000,000 steps and says so.

## Changes from 0.1

In 0.1 rotations were cells, and the result could depend on hash-map order. `Zero – R(1/5) – R(1/5)` sometimes gave `Zero` and sometimes left a stray `R(2/5)`. Moving labels onto wires removes the choice that caused this.

- `Pair ~ R` and `Pair ~ Fork`, which used to get stuck, now have rules.
- `Galois(k)` survives meeting a rotation. It used to be used up, even by `R(0)`, which should do nothing.
- `Galois(k)` must be invertible modulo $N$. `Galois(5)` next to `R(1/5)` is now an error.
- Linking a port twice is an error. It used to drop the first wire silently.
- `atom` now works; its body may contain `net` and `link`.
- `trace` prints strands with their holonomy. The "accumulated phase" and "Cantor depth" of 0.1 depended on the walk order and are gone.

## Background

- Y. Lafont, *Interaction Combinators* (1997). `Zero`, `Pair` and `Fork` follow its erasing, annihilating and commuting rules.
- D. A. Rizzi Salvadori, [*Δ-Nets*](https://arxiv.org/abs/2505.20314) (2025, revised 2026): recent work on interaction nets for optimal λ-reduction. Tits does not implement it.
- A. Connes, C. Consani, [*On the Absolute Geometry of Spec Z*](https://arxiv.org/abs/2606.06604) (2026), and L. Xu, [*Localization and Affine Schemes over F₁*](https://arxiv.org/abs/2607.04843) (2026): current $\mathbb{F}_1$-geometry. Tits uses only the elementary part, the pointed set $\mu_N\cup\{0\}$ and its automorphisms.

---

# 日本語

`Tits` は、**一元体** $\mathbb{F}_1$ と**相互作用ネット**を題材にした実験的プログラミング言語です。名前は $\mathbb{F}_1$ の発想の源であるジャック・ティッツに由来します。

プログラムは、セルをワイヤーでつないだネットです。各ワイヤーは $\mu_N \rtimes \mathrm{Gal}$ の元、つまり 1 の冪根による回転とガロア自己同型の組を運びます。`eval` はネットを正規形まで書き換えます。

**書き換えの順序は結果に影響しません。これは Lean 4 で証明済みです。** 停止する簡約はすべて、同じ歩数で同じネットに到達します。`tits certify` が出力する簡約の記録は、Lean が再生して検査します。

## 使い方

```bash
cargo run -- run examples/copy.f1
cargo run -- repl
cargo test
```

構文とコマンドは上の [Quick start](#quick-start) を参照してください。`field F1^12;` は省略でき、その場合は分母の最小公倍数を使います。

## 規則

ラベル $g=(r,u)$ は $\mathbb{Z}/N\cong\mu_N$ 上の写像 $x\mapsto r+ux$ です。ワイヤーを逆向きに読むと $\sigma(g)=(u^{-1}r,\,u^{-1})$ になります。

| 出会い | 結果 |
|---|---|
| ワイヤー $g$ とワイヤー $h$ | ワイヤー $gh$。両端が一致すれば閉路 |
| `R(a) ~ R(b)` | `R(a+b)` |
| `Galois(k) ~ R(θ)` | `R(kθ)·Galois(k)` |
| `Zero ~ Zero` | 消滅 |
| `Zero ~ Pair`、`Zero ~ Fork` | `Zero` が 2 個 |
| `Pair –g– Pair`、`Fork –g– Fork` | ラベル $g$ のワイヤーが 2 本 |
| `Pair –g– Fork` | `Fork` 2 個と `Pair` 2 個。内側の 4 本すべてに $g$ |

## Lean で証明したこと

証明は [`lean/`](lean/) にあり、Mathlib と [CSLib](https://github.com/leanprover/cslib) 4.37.1 を使います。`sorry` はありません。

| 定理 | 内容 |
|---|---|
| `Tits.diamond` | 異なる 2 つの 1 歩は、それぞれもう 1 歩で合流する |
| `Tits.normal_unique` | 正規形も、そこまでの歩数も一意 |
| `Tits.check_sound` | 受理された証明書の最終ネットは、その正規形である |
| `Tits.Phase.act_mul`、`act_faithful` | ラベルは基点付き集合 $\mu_N\cup\{0\}$ に忠実に作用する |

```bash
cd lean && lake exe cache get && lake build && cd ..   # Mathlib を取得。約 8 GB
./scripts/verify.sh
```

**証明していないこと**　Rust のプログラム自体は検証していません。証明書が保証するのは個々の実行で、パーサーが意図どおりのネットを作ったことまでは保証しません。テストでは 3,000 個のランダムなネットもランダムな順序で簡約しています。停止しないネットもあり、`eval` は 100 万歩で打ち切ってその旨を表示します。

## 0.1 からの変更

0.1 では回転もセルだったため、結果がハッシュマップの順序に左右されることがありました。`Zero – R(1/5) – R(1/5)` は、`Zero` だけになる場合と `R(2/5)` が残る場合がありました。ラベルをワイヤーに移し、原因だった向きの選択をなくしました。

- 止まっていた `Pair ~ R` と `Pair ~ Fork` に規則を追加しました。
- `Galois(k)` は回転と出会っても残ります。以前は、何もしないはずの `R(0)` に出会っても消えていました。
- `Galois(k)` は法 $N$ で可逆でなければなりません。`R(1/5)` と `Galois(5)` の併用はエラーになります。
- 同じポートを 2 回つなぐとエラーになります。以前は最初のワイヤーが黙って消えていました。
- `atom` が使えるようになりました。中には `net` と `link` を書けます。
- `trace` は各経路のホロノミーを表示します。0.1 の「累積位相」と「カントール深さ」は走査順に依存していたので廃止しました。

参考文献は上の [Background](#background) を参照してください。
