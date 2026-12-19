/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Grid matrices given by a finite local rule

A *grid rule* describes a square matrix whose vertices are laid out on a grid of cells
`(r, s)` with `r ≤ m` and `s ≤ V`, each cell holding a block of `B₀ + B₁ k` vertices: `B₀` fixed
vertices and `B₁` ladders of `k` vertices each. Cell `(r, s)` with `r, s ≥ 1` carries slot
`s - 1` of clause `r - 1` of a dense CNF formula; the cells of row `0` and column `0` carry no
slot. The entry between two vertices is a Boolean computed by a fixed finite rule from the slots
of their cells, the comparison features of their coordinates, their offset kinds and the
comparison features of their ladder indices.

This module fixes the shape and the row-major encoding `gridQuery` of such matrices; it states
no property of the permanent.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

/-- **Comparison features of two coordinates.** For a bound $n$ and coordinates $a, b$, the
booleans $b < a$, $b = a$, $b = a + 1$, $a = 0$, $a + 1 = n$, $b = 0$ and $b + 1 = n$. -/
structure Feat where
  -- The second coordinate is smaller.
  lt : Bool
  -- The coordinates are equal.
  eq : Bool
  -- The second coordinate is the successor of the first.
  succ : Bool
  -- The first coordinate is 0.
  first : Bool
  -- The first coordinate is the last one.
  last : Bool
  -- The second coordinate is 0.
  first' : Bool
  -- The second coordinate is the last one.
  last' : Bool
  deriving DecidableEq

/-- **The comparison features of two coordinates below a bound.** For $n, a, b \in \mathbb{N}$, the
features whose components are, in order, the truth values of $b < a$, $b = a$, $b = a + 1$,
$a = 0$, $a + 1 = n$, $b = 0$ and $b + 1 = n$. -/
def feat (n a b : ℕ) : Feat :=
  ⟨decide (b < a), decide (b = a), decide (b = a + 1), decide (a = 0), decide (a + 1 = n),
    decide (b = 0), decide (b + 1 = n)⟩

/-- **A finite local rule for grid matrices.** It fixes a number $B_0$ of fixed vertices and a
number $B_1$ of ladders per cell, and an entry rule: from the slots of the two cells, the row
features, the column features, the two offset kinds (one of $B_0 + B_1 + 1$) and the
ladder-index features, a Boolean entry. -/
structure GridRule where
  -- Fixed vertices per cell.
  B₀ : ℕ
  -- Ladders per cell.
  B₁ : ℕ
  -- The entry rule.
  rule : Option Bool → Option Bool → Feat → Feat → Fin (B₀ + B₁ + 1) → Fin (B₀ + B₁ + 1) →
    Feat → Bool

namespace GridRule

variable (g : GridRule)

/-- **Block size.** For a grid rule with $B_0$ fixed vertices and $B_1$ ladders per cell and a
ladder length $k$, the number $B_0 + B_1 k$ of vertices of a cell. -/
def blockSize (k : ℕ) : ℕ := g.B₀ + g.B₁ * k

/-- **Matrix size.** For a grid rule with $B_0$ fixed vertices and $B_1$ ladders per cell and
$m, V, k \in \mathbb{N}$, the number $(m + 1)(V + 1)(B_0 + B_1 k)$: $(m + 1)(V + 1)$ cells of
$B_0 + B_1 k$ vertices. -/
def size (m V k : ℕ) : ℕ := (m + 1) * (V + 1) * g.blockSize k

/-- **Offset kind.** For a grid rule with $B_0$ fixed vertices and $B_1$ ladders per cell and a
ladder length $k$, an offset $\alpha < B_0$ has kind $\alpha$ (fixed vertex $\alpha$); an offset
$\alpha \ge B_0$ with $\ell = \lfloor (\alpha - B_0) / k \rfloor < B_1$ has kind $B_0 + \ell$ (a
vertex of ladder $\ell$); every other offset has kind $B_0 + B_1$. For $k = 0$ the division
is read as $\lfloor n / 0 \rfloor = 0$, so every offset $\alpha \ge B_0$ has kind $B_0$ if
$B_1 > 0$ and kind $B_0 + B_1$ otherwise. -/
def kind (k α : ℕ) : Fin (g.B₀ + g.B₁ + 1) :=
  if h : α < g.B₀ then ⟨α, by omega⟩
  else if h' : (α - g.B₀) / k < g.B₁ then ⟨g.B₀ + (α - g.B₀) / k, by omega⟩
  else ⟨g.B₀ + g.B₁, by omega⟩

/-- **Ladder index of an offset.** For a grid rule with $B_0$ fixed vertices per cell and a
ladder length $k$, the index $(\alpha - B_0) \bmod k$ of an offset $\alpha \ge B_0$ within its
ladder, and $0$ for $\alpha < B_0$. For $k = 0$ the remainder is read as $n \bmod 0 = n$, so the
index of an offset $\alpha \ge B_0$ is then $\alpha - B_0$. -/
def ladderIdx (k α : ℕ) : ℕ := if α < g.B₀ then 0 else (α - g.B₀) % k

end GridRule

/-- **Slot of a cell.** For a dense CNF formula $\varphi$, cell $(r, s)$ with $r, s \ge 1$ carries
slot $s - 1$ of clause $r - 1$ of $\varphi$ (no slot if that clause or slot does not exist);
cells with $r = 0$ or $s = 0$ carry no slot. -/
def cellSlot (φ : CNF) (r s : ℕ) : Option Bool :=
  if r = 0 ∨ s = 0 then none else (φ.getD (r - 1) []).getD (s - 1) none

namespace GridRule

variable (g : GridRule)

/-- **Entry of a grid matrix.** Fix a grid rule, a dense CNF formula $\varphi$, $m, V, k \in
\mathbb{N}$ and the block size $B$. Vertex $i$ lies in cell $(r, s)$ at offset $\alpha$, where
$\alpha = i \bmod B$, $r = \lfloor \lfloor i / B \rfloor / (V + 1) \rfloor$ and
$s = \lfloor i / B \rfloor \bmod (V + 1)$ (for $B = 0$, read $\lfloor n / 0 \rfloor = 0$ and
$n \bmod 0 = n$). The entry between vertices $i$ and $i'$ is the entry
rule applied to the slots of their cells, the comparison features of their rows below $m + 1$, of
their columns below $V + 1$, their offset kinds, and the comparison features of their ladder
indices below $k$. -/
def entry (φ : CNF) (m V k i i' : ℕ) : Bool :=
  let B := g.blockSize k
  let α := i % B
  let r := i / B / (V + 1)
  let s := i / B % (V + 1)
  let α' := i' % B
  let r' := i' / B / (V + 1)
  let s' := i' / B % (V + 1)
  g.rule (cellSlot φ r s) (cellSlot φ r' s') (feat (m + 1) r r') (feat (V + 1) s s')
    (g.kind k α) (g.kind k α') (feat k (g.ladderIdx k α) (g.ladderIdx k α'))

/-- **The entries of a grid matrix in row-major order.** For a grid matrix of size $N$, the list
of length $N^2$ whose entry $t$ is $1$ if the entry at row $\lfloor t / N \rfloor$ and column
$t \bmod N$ holds and $0$ otherwise. -/
def entries (φ : CNF) (m V k : ℕ) : List ℕ :=
  let N := g.size m V k
  (List.range (N * N)).map fun t => if g.entry φ m V k (t / N) (t % N) then 1 else 0

/-- **The oracle query of a grid matrix.** The bitstring encoding of its dimension and its
entries in row-major order, the input format of the permanent function. -/
def query (φ : CNF) (m V k : ℕ) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (g.size m V k, g.entries φ m V k)

end GridRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
