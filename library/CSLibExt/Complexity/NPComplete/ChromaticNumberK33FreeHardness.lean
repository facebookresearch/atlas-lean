/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberK33FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# SAT reduces to CHROMATIC NUMBER for K₃,₃-free graphs

This module proves `satDec_polyManyOneRed_chromaticNumberK33Free`: SAT has a polynomial-time
many-one reduction to CHROMATIC NUMBER on the graphs with no subgraph homeomorphic to `K₃,₃`.

## The reduction

The reductions `Cslib.Complexity.Karp.reduceCol` and `GraphColoring.Transducer.convF` turn a bit
string into a simple graph that is 3-colorable exactly when SAT accepts the bit string. That graph,
with the list of edges `E` and all vertices below `R`, is replaced by a crossing-free grid with
`K = 3` (`grid R E`). The grid has a row for each number below `R`, a column for each edge, and in
every cell a planar crossover, a graph on 13 points four of which are the ends of the cell.

* In every proper 3-coloring of the crossover the left and right ends have the same color, and so
  have the bottom and top ends; every pair of colors for the left and bottom ends occurs. The right
  end of a cell is the left end of the next cell of its row and the top end is the bottom end of the
  next cell of its column. So every row and every column has one color, and without further edges
  these colors are independent.
* In the column of the edge `(u, v)`, the cell in row `u` has one more edge, which gives its four
  ends one color, and the cell in row `v` has an edge from its left to its bottom end, which gives
  them different colors. So the rows `u` and `v` have different colors.

Hence the grid is 3-colorable exactly when the graph is (`colorable_grid_iff`): the color of row `v`
is the color of the vertex `v`. The vertex count of an instance is written in binary, so `R` is not
taken from it but is twice the length of the unary encoding that `reduceCol` writes. The grid is
then computed in polynomial time (`polyRaw_grid`).

## No subdivision of K₃,₃

For `D - 1` columns, the vertex `v` of the grid is drawn at height `v / D` and at the abscissa
`abscissa D v`, and edges are drawn as straight segments, which do not cross. The order of the
vertices is the order of their heights and, at one height, the order from left to right.

A parity argument shows that a graph with such a drawing contains no subdivision of `K₃,₃`
(`not_hasK33Subdivision`). Let `c p q z` be `1` or `0` in the integers modulo `2` according to
whether the ray from the vertex `z` to the left crosses the edge `pq`. For two edges `pq` and `rs`
without a common end that do not cross,

  `c p q r + c p q s + c r s p + c r s q = [p < r] + [p < s] + [q < r] + [q < s]`.

This identity is all that the argument uses (`CrossEvenly`). Summing it over the edges of two
disjoint paths gives it for the ends of the paths. Now add these identities over the 18 pairs of
disjoint paths of a subdivision of `K₃,₃` with the branch vertices `aᵢ` and `bⱼ`. On the left every
term occurs twice, so the sum is `0`. On the right every comparison of some `aᵢ` with some `bⱼ`, or
of two of the `aᵢ`, occurs an even number of times, and the comparisons of two of the `bⱼ` add up
to `9`, which is `1` modulo `2`: a contradiction.

The identity for the edges of the grid (`grid_cross`) follows from the order of the vertices when
the edges lie in different cells, and is checked by evaluation for the edges of one cell
(`cell_check`).

Source: derived here. The NP-completeness of 3-colorability of planar graphs is due to M. R. Garey,
D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer
Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (not read; unverified).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp (edgeGraph ColProper)
open GraphColoring (GraphColoringInstance Graph)

/-! ### A parity criterion for graphs without a subdivision of K₃,₃ -/

section Criterion

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

-- Whether `x` comes before `y`, as an integer modulo `2`.
private def ltBit (x y : V) : ZMod 2 := if x < y then 1 else 0

private theorem ltBit_add_ltBit {x y : V} (h : x ≠ y) : ltBit x y + ltBit y x = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [ltBit, h, h.le.not_gt]

-- The sum of `c p q z` over the edges `pq` of a walk.
private def along (c : V → V → V → ZMod 2) {x y : V} (w : G.Walk x y) (z : V) : ZMod 2 :=
  (w.darts.map fun d => c d.fst d.snd z).sum

omit [LinearOrder V] in
private theorem along_nil (c : V → V → V → ZMod 2) (x z : V) :
    along c (.nil : G.Walk x x) z = 0 := rfl

omit [LinearOrder V] in
private theorem along_cons (c : V → V → V → ZMod 2) {x v y : V} (h : G.Adj x v)
    (w : G.Walk v y) (z : V) : along c (.cons h w) z = c x v z + along c w z := rfl

-- Two edges without a common end cross evenly, for the crossing function `c`.
private def CrossEvenly (G : SimpleGraph V) (c : V → V → V → ZMod 2) : Prop :=
  ∀ p q r s, G.Adj p q → G.Adj r s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
    c p q r + c p q s + (c r s p + c r s q) =
      ltBit p r + ltBit p s + (ltBit q r + ltBit q s)

-- Then so do an edge and a walk ...
private theorem edge_walk {c : V → V → V → ZMod 2} (hc : CrossEvenly G c) {p q : V}
    (hpq : G.Adj p q) : ∀ {r s : V} (w : G.Walk r s), p ∉ w.support → q ∉ w.support →
      c p q r + c p q s + (along c w p + along c w q) =
        ltBit p r + ltBit p s + (ltBit q r + ltBit q s)
  | r, _, .nil, _, _ => by
    rw [along_nil, along_nil]
    linear_combination (c p q r - ltBit p r - ltBit q r) * CharTwo.two_eq_zero (R := ZMod 2)
  | r, s, .cons (v := v) h w, hp, hq => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp hq
    have h₀ := hc p q r v hpq h hp.1 (fun e => hp.2 (e ▸ w.start_mem_support)) hq.1
      (fun e => hq.2 (e ▸ w.start_mem_support))
    rw [along_cons, along_cons]
    linear_combination edge_walk hc hpq w hp.2 hq.2 + h₀ -
      (c p q v - ltBit p v - ltBit q v) * CharTwo.two_eq_zero (R := ZMod 2)

-- ... and two walks.
private theorem walk_walk {c : V → V → V → ZMod 2} (hc : CrossEvenly G c) {x' y' : V}
    (w' : G.Walk x' y') : ∀ {x y : V} (w : G.Walk x y), w.support.Disjoint w'.support →
      along c w x' + along c w y' + (along c w' x + along c w' y) =
        ltBit x x' + ltBit x y' + (ltBit y x' + ltBit y y')
  | x, _, .nil, _ => by
    rw [along_nil, along_nil]
    linear_combination
      (along c w' x - ltBit x x' - ltBit x y') * CharTwo.two_eq_zero (R := ZMod 2)
  | x, y, .cons (v := v) h w, hd => by
    simp only [SimpleGraph.Walk.support_cons, List.disjoint_cons_left] at hd
    rw [along_cons, along_cons]
    linear_combination walk_walk hc w' w hd.2 + edge_walk hc h w' hd.1 (hd.2 w.start_mem_support) -
      (along c w' v - ltBit v x' - ltBit v y') * CharTwo.two_eq_zero (R := ZMod 2)

omit [LinearOrder V] in
private theorem mem_support_cases {u v x : V} (w : G.Walk u v) (hx : x ∈ w.support) :
    x = u ∨ x = v ∨ x ∈ w.support.tail.dropLast := by
  cases w with
  | nil => exact .inl (by simpa using hx)
  | cons h w =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rw [SimpleGraph.Walk.support_cons, List.tail_cons]
    have hl := List.dropLast_append_getLast w.support_ne_nil
    rw [SimpleGraph.Walk.getLast_support] at hl
    rw [← hl, List.mem_append, List.mem_singleton] at hx
    tauto

-- A graph whose edges cross evenly contains no subdivision of `K₃,₃`.
private theorem not_hasK33Subdivision {c : V → V → V → ZMod 2} (hc : CrossEvenly G c) :
    ¬ HasK33Subdivision G := by
  rintro ⟨a, b, P, hinj, -, hdisj, hbr⟩
  have ha : ∀ {i i'}, i ≠ i' → a i ≠ a i' := fun h e => h (Sum.inl_injective (hinj e))
  have hb : ∀ {j j'}, j ≠ j' → b j ≠ b j' := fun h e => h (Sum.inr_injective (hinj e))
  have hab : ∀ i j, a i ≠ b j := fun i j e =>
    Sum.inl_ne_inr (hinj (a₁ := .inl i) (a₂ := .inr j) e)
  -- Paths without a common branch vertex are disjoint, so they cross evenly.
  have cross : ∀ i j i' j', i ≠ i' → j ≠ j' →
      along c (P i j) (a i') + along c (P i j) (b j') +
          (along c (P i' j') (a i) + along c (P i' j') (b j)) =
        ltBit (a i) (a i') + ltBit (a i) (b j') +
          (ltBit (b j) (a i') + ltBit (b j) (b j')) := by
    intro i j i' j' hi hj
    refine walk_walk hc (P i' j') (P i j) fun x hx hx' => ?_
    rcases mem_support_cases _ hx with rfl | rfl | h <;>
      rcases mem_support_cases _ hx' with h' | h' | h'
    · exact ha hi h'
    · exact hab _ _ h'
    · exact (hbr i' j' i).1 h'
    · exact hab _ _ h'.symm
    · exact hb hj h'
    · exact (hbr i' j' j).2 h'
    · exact (hbr i j i').1 (h' ▸ h)
    · exact (hbr i j j').2 (h' ▸ h)
    · exact hdisj i j i' j' (fun e => hi (congrArg Prod.fst e)) h h'
  have order := fun j j' (h : j ≠ j') => ltBit_add_ltBit (hb h)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have : (1 : ZMod 2) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      cross 0 0 1 1 h01 h01 + cross 0 1 1 0 h01 h01.symm + cross 0 0 1 2 h01 h02 +
      cross 0 2 1 0 h01 h02.symm + cross 0 1 1 2 h01 h12 + cross 0 2 1 1 h01 h12.symm +
      cross 0 0 2 1 h02 h01 + cross 0 1 2 0 h02 h01.symm + cross 0 0 2 2 h02 h02 +
      cross 0 2 2 0 h02 h02.symm + cross 0 1 2 2 h02 h12 + cross 0 2 2 1 h02 h12.symm +
      cross 1 0 2 1 h12 h01 + cross 1 1 2 0 h12 h01.symm + cross 1 0 2 2 h12 h02 +
      cross 1 2 2 0 h12 h02.symm + cross 1 1 2 2 h12 h12 + cross 1 2 2 1 h12 h12.symm +
      order 0 1 h01 + order 0 2 h02 + order 1 2 h12
  exact absurd this (by decide)

end Criterion

/-! ### The grid -/

-- A cell has the points `(h, 0)` with `h ≤ 11`, at height `h`, and the point `(3, 1)`, at height
-- `3`. The points `(3, 0)` and `(3, 1)` are its left and right ends and `(0, 0)` and `(11, 0)` its
-- bottom and top ends. In the drawing below, the points are labeled by their heights:
--
--       height 11  .  11   .   .   .
--              10  .   .   .  10   .
--               9  .   .   9   .   .
--               8  .   .   8   .   .
--               7  .   7   .   .   .
--               6  .   .   6   .   .
--               5  .   .   .   5   .
--               4  .   4   .   .   .
--               3  3   .   .   .   3
--               2  .   2   .   .   .
--               1  .   .   .   1   .
--               0  .   0   .   .   .
--        abscissa  0   1   2   3   4
--
-- `abscissas` lists the abscissas of the points `(h, 0)` with `h ≤ 10`; the top end is above the
-- bottom end.
private def abscissas : List ℕ := [1, 3, 1, 0, 1, 3, 2, 1, 2, 2, 3]

-- The edges of the crossover, each with its lower end first.
private def crossover : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((0, 0), (6, 0)), ((1, 0), (3, 1)), ((1, 0), (6, 0)),
    ((2, 0), (3, 0)), ((2, 0), (4, 0)), ((3, 0), (4, 0)), ((3, 0), (7, 0)), ((3, 1), (5, 0)),
    ((3, 1), (10, 0)), ((4, 0), (6, 0)), ((4, 0), (8, 0)), ((5, 0), (6, 0)), ((5, 0), (8, 0)),
    ((5, 0), (9, 0)), ((5, 0), (10, 0)), ((6, 0), (8, 0)), ((7, 0), (9, 0)), ((7, 0), (11, 0)),
    ((8, 0), (9, 0)), ((9, 0), (11, 0)), ((10, 0), (11, 0))]

-- The edge that gives the left and bottom ends of a crossover the same color.
private def equalEdge : (ℕ × ℕ) × (ℕ × ℕ) := ((3, 0), (9, 0))

-- The edge that gives them different colors.
private def unequalEdge : (ℕ × ℕ) × (ℕ × ℕ) := ((0, 0), (3, 0))

-- The edges of the cell in row `i` of the column of the edge `e`.
private def cellEdges (e : ℕ × ℕ) (i : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  crossover ++ ((if i = e.1 then [equalEdge] else []) ++ if i = e.2 then [unequalEdge] else [])

-- The vertex at the point `p` of the cell in column `k` and row `i` of a grid with `D - 1` columns.
-- The right end of a cell is the left end of the cell in column `k + 1`, and its top end is the
-- bottom end of the cell in row `i + 1`.
private def vertex (D k i : ℕ) (p : ℕ × ℕ) : ℕ := (11 * i + p.1) * D + (k + p.2)

-- The edge of the grid at the edge `t` of a cell.
private def place (D k i : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (vertex D k i t.1, vertex D k i t.2)

-- The edges of the grid, column by column.
private def gridEdges (R : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.zipIdx.flatMap fun e => (List.range R).flatMap fun i =>
    (cellEdges e.1 i).map (place (E.length + 1) e.2 i)

-- The grid for a graph with the edges `E` between vertices below `R`.
private def grid (R : ℕ) (E : List (ℕ × ℕ)) : GraphColoringInstance :=
  ((11 * R + 1) * (E.length + 1), gridEdges R E, 3)

private theorem mem_gridEdges {R : ℕ} {E : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ gridEdges R E ↔ ∃ k e, E[k]? = some e ∧ ∃ i < R, ∃ t ∈ cellEdges e i,
      x = place (E.length + 1) k i t := by
  simp only [gridEdges, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨e, he, i, hi, t, ht, rfl⟩
    exact ⟨e.2, e.1, List.mem_zipIdx_iff_getElem?.mp he, i, hi, t, ht, rfl⟩
  · rintro ⟨k, e, he, i, hi, t, ht, rfl⟩
    exact ⟨(e, k), List.mem_zipIdx_iff_getElem?.mpr he, i, hi, t, ht, rfl⟩

-- All the edges that a cell can have.
private def allEdges : List ((ℕ × ℕ) × (ℕ × ℕ)) := crossover ++ [equalEdge, unequalEdge]

private theorem mem_allEdges {e : ℕ × ℕ} {i : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ cellEdges e i) : t ∈ allEdges := by
  simp only [cellEdges, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ht
  simp only [allEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem allEdges_spec : ∀ t ∈ allEdges, t.1.1 < t.2.1 ∧ t.2.1 ≤ 11 ∧
    t.1.2 ≤ 1 ∧ t.2.2 ≤ 1 ∧ (t.1.2 = 1 → t.1.1 = 3) ∧ (t.2.2 = 1 → t.2.1 = 3) := by decide

/-! ### The drawing of the grid -/

-- The abscissa of the vertex `v`, for `D - 1` columns of width `4`; its height is `v / D`.
private def abscissa (D v : ℕ) : ℤ := 4 * (v % D : ℕ) + (abscissas.getD (v / D % 11) 0 : ℕ)

-- The vertex `z` lies to the right of the line through `p` and the higher vertex `q`.
private abbrev Right (D p q z : ℕ) : Prop :=
  (abscissa D q - abscissa D p) * ((z / D : ℕ) - (p / D : ℕ)) <
    (abscissa D z - abscissa D p) * ((q / D : ℕ) - (p / D : ℕ))

-- Whether the ray from the vertex `z` to the left crosses the edge from the vertex `p` up to the
-- vertex `q`, for an edge of a cell in the column `min (p % D) (q % D)`: the vertex `z` comes
-- between `p` and `q`, and it is in a later column, or in this column and to the right of the edge.
private def crosses (D p q z : ℕ) : ZMod 2 :=
  if p < z ∧ z < q ∧
      (min (p % D) (q % D) < z % D ∨ z % D = min (p % D) (q % D) ∧ Right D p q z) then 1 else 0

section Drawing

variable {D k i : ℕ}

private theorem mul_add_lt_iff {x y a b : ℕ} (ha : a < D) (hb : b < D) :
    x * D + a < y * D + b ↔ x < y ∨ x = y ∧ a < b := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · omega
  · exact iff_of_false (by nlinarith) (by omega)

private theorem vertex_mod {p : ℕ × ℕ} (h : k + p.2 < D) : vertex D k i p % D = k + p.2 := by
  rw [vertex, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem vertex_div {p : ℕ × ℕ} (h : k + p.2 < D) :
    vertex D k i p / D = 11 * i + p.1 := by
  rw [vertex, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h,
    Nat.zero_add]

private theorem vertex_lt_iff {k' i' : ℕ} {p q : ℕ × ℕ} (hp : k + p.2 < D) (hq : k' + q.2 < D) :
    vertex D k i p < vertex D k' i' q ↔
      11 * i + p.1 < 11 * i' + q.1 ∨ 11 * i + p.1 = 11 * i' + q.1 ∧ k + p.2 < k' + q.2 :=
  mul_add_lt_iff hp hq

private theorem column_eq {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ allEdges) (hk : k + 1 < D) :
    min (vertex D k i t.1 % D) (vertex D k i t.2 % D) = k := by
  obtain ⟨h₁, -, h₂, h₃, h₄, h₅⟩ := allEdges_spec t ht
  rw [vertex_mod (by omega), vertex_mod (by omega)]
  omega

private theorem fst_lt_snd {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ allEdges) (hk : k + 1 < D) :
    vertex D k i t.1 < vertex D k i t.2 := by
  obtain ⟨h₁, -, h₂, h₃, -⟩ := allEdges_spec t ht
  exact (vertex_lt_iff (by omega) (by omega)).2 (.inl (by omega))

/-! #### Edges in one cell

The drawing of a cell is a translate of the drawing of the grid with one cell, where the crossings
are evaluated. -/

private theorem right_translate {p q z : ℕ × ℕ} (hk : k + 1 < D) (hp : p.2 ≤ 1) (hq : q.2 ≤ 1)
    (hz : z.2 ≤ 1) : Right D (vertex D k i p) (vertex D k i q) (vertex D k i z) ↔
      Right 2 (vertex 2 0 0 p) (vertex 2 0 0 q) (vertex 2 0 0 z) := by
  simp only [Right, abscissa]
  rw [vertex_mod (D := D) (p := p) (by omega), vertex_mod (D := D) (p := q) (by omega),
    vertex_mod (D := D) (p := z) (by omega), vertex_div (D := D) (p := p) (by omega),
    vertex_div (D := D) (p := q) (by omega), vertex_div (D := D) (p := z) (by omega),
    vertex_mod (D := 2) (p := p) (by omega), vertex_mod (D := 2) (p := q) (by omega),
    vertex_mod (D := 2) (p := z) (by omega), vertex_div (D := 2) (p := p) (by omega),
    vertex_div (D := 2) (p := q) (by omega), vertex_div (D := 2) (p := z) (by omega)]
  simp only [Nat.mul_add_mod]
  exact iff_of_eq (congrArg₂ (· < ·) (by push_cast; ring) (by push_cast; ring))

private theorem crosses_translate {t : (ℕ × ℕ) × (ℕ × ℕ)} {z : ℕ × ℕ} (ht : t ∈ allEdges)
    (hk : k + 1 < D) (hz : z.2 ≤ 1) :
    crosses D (vertex D k i t.1) (vertex D k i t.2) (vertex D k i z) =
      crosses 2 (vertex 2 0 0 t.1) (vertex 2 0 0 t.2) (vertex 2 0 0 z) := by
  obtain ⟨-, -, h₁, h₂, -⟩ := allEdges_spec t ht
  rw [crosses, crosses, column_eq ht hk, column_eq ht (by omega),
    vertex_mod (D := D) (p := z) (by omega), vertex_mod (D := 2) (p := z) (by omega)]
  refine if_congr ?_ rfl rfl
  rw [vertex_lt_iff (by omega) (by omega), vertex_lt_iff (by omega) (by omega),
    vertex_lt_iff (by omega) (by omega), vertex_lt_iff (by omega) (by omega),
    right_translate hk h₁ h₂ hz]
  omega

private theorem ltBit_translate {p q : ℕ × ℕ} (hk : k + 1 < D) (hp : p.2 ≤ 1) (hq : q.2 ≤ 1) :
    ltBit (vertex D k i p) (vertex D k i q) = ltBit (vertex 2 0 0 p) (vertex 2 0 0 q) := by
  refine if_congr ?_ rfl rfl
  rw [vertex_lt_iff (by omega) (by omega), vertex_lt_iff (by omega) (by omega)]
  omega

-- Two edges of a cell without a common end cross evenly.
private theorem cell_check : ∀ t ∈ allEdges, ∀ t' ∈ allEdges,
    t.1 ≠ t'.1 → t.1 ≠ t'.2 → t.2 ≠ t'.1 → t.2 ≠ t'.2 →
      crosses 2 (vertex 2 0 0 t.1) (vertex 2 0 0 t.2) (vertex 2 0 0 t'.1) +
          crosses 2 (vertex 2 0 0 t.1) (vertex 2 0 0 t.2) (vertex 2 0 0 t'.2) +
          (crosses 2 (vertex 2 0 0 t'.1) (vertex 2 0 0 t'.2) (vertex 2 0 0 t.1) +
            crosses 2 (vertex 2 0 0 t'.1) (vertex 2 0 0 t'.2) (vertex 2 0 0 t.2)) =
        ltBit (vertex 2 0 0 t.1) (vertex 2 0 0 t'.1) +
          ltBit (vertex 2 0 0 t.1) (vertex 2 0 0 t'.2) +
          (ltBit (vertex 2 0 0 t.2) (vertex 2 0 0 t'.1) +
            ltBit (vertex 2 0 0 t.2) (vertex 2 0 0 t'.2)) := by
  decide +kernel

-- The left end of a cell is not to the right of any of its edges.
private theorem left_check : ∀ t ∈ allEdges, t.1.1 ≤ 3 → 3 ≤ t.2.1 →
    ¬ Right 2 (vertex 2 0 0 t.1) (vertex 2 0 0 t.2) (vertex 2 0 0 (3, 0)) := by
  decide +kernel

/-! #### Edges in different columns -/

-- A vertex of a later column is to the right of an edge.
private theorem crosses_later {k' i' : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} {z : ℕ × ℕ} (ht : t ∈ allEdges)
    (hz : z.2 ≤ 1) (hk : k < k') (hk' : k' + 1 < D)
    (h₁ : vertex D k i t.1 ≠ vertex D k' i' z) (h₂ : vertex D k i t.2 ≠ vertex D k' i' z) :
    crosses D (vertex D k i t.1) (vertex D k i t.2) (vertex D k' i' z) =
      ltBit (vertex D k i t.1) (vertex D k' i' z) +
        ltBit (vertex D k i t.2) (vertex D k' i' z) := by
  have hlt := fst_lt_snd (i := i) ht (show k + 1 < D by omega)
  rw [crosses, column_eq ht (by omega), vertex_mod (p := z) (by omega)]
  simp only [show k < k' + z.2 by omega, true_or, and_true]
  generalize vertex D k i t.1 = p at *
  generalize vertex D k i t.2 = q at *
  generalize vertex D k' i' z = r at *
  rcases lt_or_gt_of_ne h₁ with h | h <;> rcases lt_or_gt_of_ne h₂ with h' | h'
  · simp only [ltBit, h, h', h'.le.not_gt, and_false, ite_true, ite_false]
    decide
  · simp [ltBit, h, h', h'.le.not_gt]
  · omega
  · simp [ltBit, h.le.not_gt, h'.le.not_gt]

-- A vertex of an earlier column is not.
private theorem crosses_earlier {k' i' : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} {z : ℕ × ℕ}
    (ht : t ∈ allEdges) (hz : z.2 ≤ 1) (hz' : z.2 = 1 → z.1 = 3) (hk : k < k')
    (hk' : k' + 1 < D) :
    crosses D (vertex D k' i' t.1) (vertex D k' i' t.2) (vertex D k i z) = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := allEdges_spec t ht
  rw [crosses, column_eq ht hk', vertex_mod (p := z) (by omega), ite_eq_right]
  rintro ⟨hl, hr, h | ⟨h, hR⟩⟩
  · omega
  · obtain ⟨z₁, z₂⟩ := z
    dsimp only at hz hz' h
    obtain rfl : z₂ = 1 := by omega
    obtain rfl := hz' rfl
    obtain rfl : k' = k + 1 := by omega
    rw [vertex_lt_iff (by omega) (by dsimp only; omega)] at hl
    rw [vertex_lt_iff (by dsimp only; omega) (by omega)] at hr
    dsimp only at hl hr
    obtain rfl : i = i' := by omega
    -- The right end of a cell is the left end of the next one.
    rw [show vertex D k i (3, 1) = vertex D (k + 1) i (3, 0) from rfl,
      right_translate hk' h₃ h₄ (Nat.zero_le 1)] at hR
    exact left_check t ht (by omega) (by omega) hR

/-! #### All edges -/

-- Two edges of the grid without a common end cross evenly. Here the first one is not in a later
-- column than the second, nor in a later row of the same column.
private theorem grid_cross {k' i' : ℕ} {t t' : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ allEdges)
    (ht' : t' ∈ allEdges) (hk : k + 1 < D) (hk' : k' + 1 < D) (h : k < k' ∨ k = k' ∧ i ≤ i')
    (h₁₁ : vertex D k i t.1 ≠ vertex D k' i' t'.1) (h₁₂ : vertex D k i t.1 ≠ vertex D k' i' t'.2)
    (h₂₁ : vertex D k i t.2 ≠ vertex D k' i' t'.1)
    (h₂₂ : vertex D k i t.2 ≠ vertex D k' i' t'.2) :
    crosses D (vertex D k i t.1) (vertex D k i t.2) (vertex D k' i' t'.1) +
        crosses D (vertex D k i t.1) (vertex D k i t.2) (vertex D k' i' t'.2) +
        (crosses D (vertex D k' i' t'.1) (vertex D k' i' t'.2) (vertex D k i t.1) +
          crosses D (vertex D k' i' t'.1) (vertex D k' i' t'.2) (vertex D k i t.2)) =
      ltBit (vertex D k i t.1) (vertex D k' i' t'.1) +
        ltBit (vertex D k i t.1) (vertex D k' i' t'.2) +
        (ltBit (vertex D k i t.2) (vertex D k' i' t'.1) +
          ltBit (vertex D k i t.2) (vertex D k' i' t'.2)) := by
  obtain ⟨-, s₁, s₂, s₃, s₄, s₅⟩ := allEdges_spec t ht
  obtain ⟨-, -, s₂', s₃', s₄', s₅'⟩ := allEdges_spec t' ht'
  have hlt := allEdges_spec t ht |>.1
  rcases h with h | ⟨rfl, h⟩
  · rw [crosses_later ht s₂' h hk' h₁₁ h₂₁, crosses_later ht s₃' h hk' h₁₂ h₂₂,
      crosses_earlier ht' s₂ s₄ h hk', crosses_earlier ht' s₃ s₅ h hk']
    ring
  rcases h.lt_or_eq with h | rfl
  · -- In one column, the vertices of the lower cell come first.
    have key : ∀ p q : ℕ × ℕ, p.1 ≤ 11 → p.2 ≤ 1 → (p.2 = 1 → p.1 = 3) → q.2 ≤ 1 →
        (q.2 = 1 → q.1 = 3) → vertex D k i p ≠ vertex D k i' q →
          vertex D k i p < vertex D k i' q := by
      intro p q hp hp' hp'' hq hq' hne
      rw [vertex_lt_iff (by omega) (by omega)]
      by_contra hcon
      refine hne ?_
      rw [vertex, vertex, show 11 * i + p.1 = 11 * i' + q.1 by omega, show p.2 = q.2 by omega]
    have k₁₁ := key _ _ (by omega) s₂ s₄ s₂' s₄' h₁₁
    have k₁₂ := key _ _ (by omega) s₂ s₄ s₃' s₅' h₁₂
    have k₂₁ := key _ _ s₁ s₃ s₅ s₂' s₄' h₂₁
    have k₂₂ := key _ _ s₁ s₃ s₅ s₃' s₅' h₂₂
    simp only [crosses, ltBit, k₁₁, k₁₂, k₂₁, k₂₂, k₁₁.le.not_gt, k₂₁.le.not_gt, k₂₂.le.not_gt,
      false_and, and_false, ite_false, ite_true]
    decide
  · rw [crosses_translate ht hk s₂', crosses_translate ht hk s₃', crosses_translate ht' hk s₂,
      crosses_translate ht' hk s₃, ltBit_translate hk s₂ s₂', ltBit_translate hk s₂ s₃',
      ltBit_translate hk s₃ s₂', ltBit_translate hk s₃ s₃']
    exact cell_check t ht t' ht' (fun h => h₁₁ (by rw [h])) (fun h => h₁₂ (by rw [h]))
      (fun h => h₂₁ (by rw [h])) (fun h => h₂₂ (by rw [h]))

end Drawing

/-! ### The grid contains no subdivision of K₃,₃ -/

-- The same without the condition on the cells.
private theorem gridEdges_cross {R : ℕ} {E : List (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ gridEdges R E)
    (hy : y ∈ gridEdges R E) (h₁₁ : x.1 ≠ y.1) (h₁₂ : x.1 ≠ y.2) (h₂₁ : x.2 ≠ y.1)
    (h₂₂ : x.2 ≠ y.2) :
    crosses (E.length + 1) x.1 x.2 y.1 + crosses (E.length + 1) x.1 x.2 y.2 +
        (crosses (E.length + 1) y.1 y.2 x.1 + crosses (E.length + 1) y.1 y.2 x.2) =
      ltBit x.1 y.1 + ltBit x.1 y.2 + (ltBit x.2 y.1 + ltBit x.2 y.2) := by
  obtain ⟨k, e, he, i, -, t, ht, hxt⟩ := mem_gridEdges.mp hx
  obtain ⟨k', e', he', i', -, t', ht', hyt⟩ := mem_gridEdges.mp hy
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hk' := (List.getElem?_eq_some_iff.mp he').1
  obtain ⟨p, q⟩ := x
  obtain ⟨r, s⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyt
  by_cases h : k < k' ∨ k = k' ∧ i ≤ i'
  · exact grid_cross (mem_allEdges ht) (mem_allEdges ht') (by omega) (by omega) h h₁₁ h₁₂ h₂₁ h₂₂
  · have hc := grid_cross (D := E.length + 1) (mem_allEdges ht') (mem_allEdges ht) (by omega)
      (by omega) (by omega) h₁₁.symm h₂₁.symm h₁₂.symm h₂₂.symm
    linear_combination (norm := (ring_nf; reduce_mod_char)) hc + ltBit_add_ltBit h₁₁ +
      ltBit_add_ltBit h₁₂ + ltBit_add_ltBit h₂₁ + ltBit_add_ltBit h₂₂

private theorem gridEdges_lt {R : ℕ} {E : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ gridEdges R E) :
    x.1 < x.2 ∧ x.2 < (11 * R + 1) * (E.length + 1) := by
  obtain ⟨k, e, he, i, hi, t, ht, rfl⟩ := mem_gridEdges.mp hx
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, h₁, -, h₂, -⟩ := allEdges_spec t (mem_allEdges ht)
  exact ⟨fst_lt_snd (mem_allEdges ht) (by omega), (mul_add_lt_iff (y := 11 * R + 1) (b := 0)
    (by omega) (by omega)).2 (.inl (by omega))⟩

private theorem graph_grid_adj {R : ℕ} {E : List (ℕ × ℕ)} {p q : Fin (grid R E).1} :
    (Graph (grid R E)).Adj p q ↔
      p ≠ q ∧ (((p : ℕ), (q : ℕ)) ∈ gridEdges R E ∨ ((q : ℕ), (p : ℕ)) ∈ gridEdges R E) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem not_hasK33Subdivision_grid (R : ℕ) (E : List (ℕ × ℕ)) :
    ¬ HasK33Subdivision (Graph (grid R E)) := by
  refine not_hasK33Subdivision
    (c := fun p q z => crosses (E.length + 1) (min (p : ℕ) q) (max (p : ℕ) q) z) ?_
  intro p q r s hpq hrs h₁₁ h₁₂ h₂₁ h₂₂
  have v₁₁ := Fin.val_ne_of_ne h₁₁
  have v₁₂ := Fin.val_ne_of_ne h₁₂
  have v₂₁ := Fin.val_ne_of_ne h₂₁
  have v₂₂ := Fin.val_ne_of_ne h₂₂
  simp only [show ∀ x y : Fin (grid R E).1, ltBit x y = ltBit (x : ℕ) y from
    fun _ _ => if_congr Iff.rfl rfl rfl]
  rcases (graph_grid_adj.mp hpq).2 with hx | hx <;>
    rcases (graph_grid_adj.mp hrs).2 with hy | hy <;>
    have hlx := (gridEdges_lt hx).1.le <;> have hly := (gridEdges_lt hy).1.le <;>
    dsimp only at hlx hly <;>
    simp only [min_eq_left hlx, min_eq_right hlx, max_eq_left hlx, max_eq_right hlx,
      min_eq_left hly, min_eq_right hly, max_eq_left hly, max_eq_right hly]
  · linear_combination gridEdges_cross hx hy v₁₁ v₁₂ v₂₁ v₂₂
  · linear_combination gridEdges_cross hx hy v₁₂ v₁₁ v₂₂ v₂₁
  · linear_combination gridEdges_cross hx hy v₂₁ v₂₂ v₁₁ v₁₂
  · linear_combination gridEdges_cross hx hy v₂₂ v₂₁ v₁₂ v₁₁

/-! ### The grid is well formed -/

private theorem place_injOn {D k i : ℕ} (hk : k + 1 < D) {t t' : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ allEdges) (ht' : t' ∈ allEdges) (h : place D k i t = place D k i t') : t = t' := by
  obtain ⟨-, -, h₁, h₂, -⟩ := allEdges_spec t ht
  obtain ⟨-, -, h₁', h₂', -⟩ := allEdges_spec t' ht'
  have key : ∀ p q : ℕ × ℕ, p.2 ≤ 1 → q.2 ≤ 1 → vertex D k i p = vertex D k i q → p = q := by
    intro p q hp hq hpq
    have hd := vertex_div (D := D) (k := k) (i := i) (p := p) (by omega)
    have hm := vertex_mod (D := D) (k := k) (i := i) (p := p) (by omega)
    rw [hpq, vertex_div (by omega)] at hd
    rw [hpq, vertex_mod (by omega)] at hm
    exact Prod.ext (by omega) (by omega)
  exact Prod.ext (key _ _ h₁ h₁' (congrArg Prod.fst h)) (key _ _ h₂ h₂' (congrArg Prod.snd h))

private theorem nodup_gridEdges (R : ℕ) (E : List (ℕ × ℕ)) : (gridEdges R E).Nodup := by
  have hlt : ∀ e ∈ E.zipIdx, e.2 < E.length := fun e he =>
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)).1
  refine List.nodup_flatMap.mpr ⟨fun e he => List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩, ?_⟩
  · -- the edges of a cell
    have := hlt e he
    refine List.Nodup.map_on (fun t ht t' ht' h =>
      place_injOn (by omega) (mem_allEdges ht) (mem_allEdges ht') h) ?_
    unfold cellEdges
    split_ifs <;> decide
  · -- the cells of a column: the lower end of an edge determines the row
    have := hlt e he
    refine List.pairwise_lt_range.imp fun {i i'} hii x hx hx' => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t', ht', h⟩ := List.mem_map.mp hx'
    obtain ⟨h₁, h₂, h₃, -⟩ := allEdges_spec t (mem_allEdges ht)
    obtain ⟨h₁', h₂', h₃', -⟩ := allEdges_spec t' (mem_allEdges ht')
    have h := congrArg (fun x => x.1 / (E.length + 1)) h
    simp only [place] at h
    rw [vertex_div (by omega), vertex_div (by omega)] at h
    omega
  · -- the columns
    refine (List.pairwise_map.mp (List.nodup_zipIdx_map_snd E)).imp_of_mem
      fun {e e'} he he' hne x hx hx' => hne ?_
    have := hlt e he
    have := hlt e' he'
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i', -, hx'⟩ := List.mem_flatMap.mp hx'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t', ht', h⟩ := List.mem_map.mp hx'
    rw [← column_eq (D := E.length + 1) (k := e.2) (i := i) (mem_allEdges ht) (by omega),
      ← column_eq (D := E.length + 1) (k := e'.2) (i := i') (mem_allEdges ht') (by omega)]
    exact (congrArg (fun x => min (x.1 % (E.length + 1)) (x.2 % (E.length + 1))) h).symm

private theorem wellFormed_grid (R : ℕ) (E : List (ℕ × ℕ)) : WellFormed (grid R E) := by
  refine ⟨⟨nodup_gridEdges R E, fun x hx => ?_⟩, Nat.succ_pos 2, not_hasK33Subdivision_grid R E⟩
  obtain ⟨h₁, h₂⟩ := gridEdges_lt hx
  exact ⟨h₁.trans h₂, h₂, h₁.ne, fun h => h₁.not_gt (gridEdges_lt h).1⟩

/-! ### Colorings of the grid -/

-- The color of the point `(h, 0)` of a cell whose row has the color `a` and whose column has the
-- color `b`; the third color is `-(a + b)` when `a` and `b` are different.
private def shade (a b : Fin 3) (h : ℕ) : Fin 3 :=
  (if a = b then [a, a + 1, a + 2, a, a + 1, a + 1, a + 2, a + 1, a, a + 2, a + 2]
    else [b, -(a + b), -(a + b), a, b, b, a, -(a + b), -(a + b), a, -(a + b)]).getD h 0

private theorem shade_crossover : ∀ a b : Fin 3, ∀ t ∈ crossover,
    shade a b (t.1.1 % 11) ≠ shade a b (t.2.1 % 11) := by decide

private theorem shade_equal : ∀ a : Fin 3, shade a a 3 ≠ shade a a 9 := by decide

private theorem shade_left : ∀ a b : Fin 3, shade a b 3 = a := by decide

private theorem shade_bottom : ∀ a b : Fin 3, shade a b 0 = b := by decide

-- Three colors: two vertices joined to the ends of an edge have the same color, and of three
-- neighbors `s`, `w`, `p` of one vertex, two have the same color.
private theorem same_color : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

private theorem corner : ∀ s w p d : Fin 3, s ≠ d → w ≠ d → d ≠ p → w ≠ p → s = w ∨ s = p := by
  decide

private theorem ends_agree {s w e n p q : Fin 3} (h₁ : w ≠ p) (h₂ : e ≠ p) (h₃ : s ≠ q)
    (h₄ : n ≠ q) (c₁ : s = w ∨ s = p) (c₂ : e = s ∨ e = q) (c₃ : n = e ∨ n = p)
    (c₄ : w = n ∨ w = q) : w = e ∧ s = n ∧ (w ≠ q → w = s) := by
  grind

-- In a proper coloring of the crossover, opposite ends have the same color; with the edge
-- `equalEdge`, the left and bottom ends do as well.
private theorem crossover_sound {g : ℕ × ℕ → Fin 3} (h : ∀ t ∈ crossover, g t.1 ≠ g t.2) :
    g (3, 0) = g (3, 1) ∧ g (0, 0) = g (11, 0) ∧
      (g (3, 0) ≠ g (9, 0) → g (3, 0) = g (0, 0)) := by
  simp only [crossover, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉,
    h₂₀, h₂₁, h₂₂, h₂₃⟩ := h
  -- The points `5` and `4` have the same color, and so have `9` and `6`.
  have e₅ := same_color _ _ _ _ h₁₈ h₁₄ h₁₅ h₁₂ h₁₃
  have e₉ := same_color _ _ _ _ h₁₅ h₁₆.symm h₂₁.symm h₁₄.symm h₁₈
  -- The neighbors of the points `2`, `1`, `10` and `7`.
  have c₁ := corner _ _ _ _ h₂ h₆.symm h₇ h₈
  have c₂ := corner _ _ _ _ h₄.symm h₁ h₅ h₃
  have c₃ := corner _ _ _ _ h₂₃.symm h₁₁ h₁₇.symm h₁₀
  have c₄ := corner _ _ _ _ h₉ h₂₀.symm h₁₉ h₂₂.symm
  rw [e₅] at c₃ h₁₀
  rw [e₉] at c₄ h₂₂ ⊢
  exact ends_agree h₈ h₁₀ h₃ h₂₂.symm c₁ c₂ c₃ c₄

-- The coloring of the grid from a coloring `f` of the graph: row `i` has the color `f i` and the
-- column of the edge `(u, v)` the color `f u`.
private def gridColor (f : ℕ → Fin 3) (E : List (ℕ × ℕ)) (v : ℕ) : Fin 3 :=
  shade (f (v / (E.length + 1) / 11)) (f (E.getD (v % (E.length + 1)) (0, 0)).1)
    (v / (E.length + 1) % 11)

private theorem gridColor_vertex (f : ℕ → Fin 3) {E : List (ℕ × ℕ)} {k i : ℕ} {e : ℕ × ℕ}
    (he : E[k]? = some e) {p : ℕ × ℕ} (h₁ : p.1 ≤ 11) (h₂ : p.2 ≤ 1) (h₃ : p.2 = 1 → p.1 = 3) :
    gridColor f E (vertex (E.length + 1) k i p) = shade (f i) (f e.1) (p.1 % 11) := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  rw [gridColor, vertex_div (by omega), vertex_mod (by omega), Nat.mul_add_mod]
  obtain ⟨a, b⟩ := p
  dsimp only at h₁ h₂ h₃ ⊢
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · rw [show E.getD (k + 0) (0, 0) = e by simp [List.getD_eq_getElem?_getD, he]]
    rcases h₁.lt_or_eq with h | rfl
    · rw [show (11 * i + a) / 11 = i by omega]
    · -- the top end is the bottom end of the next cell
      rw [show 11 % 11 = 0 from rfl, shade_bottom, shade_bottom]
  · -- the right end is the left end of the next cell
    obtain rfl := h₃ rfl
    rw [show (11 * i + 3) / 11 = i by omega, show 3 % 11 = 3 from rfl, shade_left, shade_left]

private theorem colProper_gridColor {f : ℕ → Fin 3} {E : List (ℕ × ℕ)} (hf : ColProper f E)
    (R : ℕ) : ColProper (gridColor f E) (gridEdges R E) := by
  intro x hx
  obtain ⟨k, e, he, i, -, t, ht, rfl⟩ := mem_gridEdges.mp hx
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := allEdges_spec t (mem_allEdges ht)
  simp only [place]
  rw [gridColor_vertex f he (by omega) h₃ h₅, gridColor_vertex f he h₂ h₄ h₆]
  simp only [cellEdges, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ht
  rcases ht with ht | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact shade_crossover _ _ t ht
  · exact shade_equal _
  · simp only [unequalEdge, show 0 % 11 = 0 from rfl, show 3 % 11 = 3 from rfl, shade_bottom,
      shade_left]
    exact hf e (List.mem_of_getElem? he)

private theorem colProper_of_grid {g : ℕ → Fin 3} {R : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < R ∧ e.2 < R) (hg : ColProper g (gridEdges R E)) :
    ColProper (fun i => g (vertex (E.length + 1) 0 i (3, 0))) E := by
  have hcell : ∀ k e, E[k]? = some e → ∀ i < R, ∀ t ∈ cellEdges e i,
      g (vertex (E.length + 1) k i t.1) ≠ g (vertex (E.length + 1) k i t.2) :=
    fun k e he i hi t ht => hg _ (mem_gridEdges.mpr ⟨k, e, he, i, hi, t, ht, rfl⟩)
  have hends := fun k e he i hi =>
    crossover_sound (g := fun p => g (vertex (E.length + 1) k i p)) fun t ht =>
      hcell k e he i hi t (List.mem_append_left _ ht)
  -- Every row has one color ...
  have hrow : ∀ i < R, ∀ k ≤ E.length,
      g (vertex (E.length + 1) k i (3, 0)) = g (vertex (E.length + 1) 0 i (3, 0)) := by
    intro i hi k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun hk =>
        (hends k E[k] (List.getElem?_eq_getElem (by omega)) i hi).1.symm.trans (ih (by omega))
  -- ... and so has every column.
  have hcol : ∀ k e, E[k]? = some e → ∀ i ≤ R,
      g (vertex (E.length + 1) k i (0, 0)) = g (vertex (E.length + 1) k 0 (0, 0)) := by
    intro k e he i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi =>
        (hends k e he i (by omega)).2.1.symm.trans (ih (by omega))
  intro e he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨h₁, h₂⟩ := hE e he
  have hle := (List.getElem?_eq_some_iff.mp hk).1.le
  -- The column of `e` has the color of the row of its first end, and not that of its second end.
  have hu := (hends k e hk e.1 h₁).2.2 (hcell k e hk e.1 h₁ equalEdge (by simp [cellEdges]))
  have hv := hcell k e hk e.2 h₂ unequalEdge (by simp [cellEdges])
  dsimp only at hu ⊢
  rw [← hrow e.1 h₁ k hle, ← hrow e.2 h₂ k hle, hu, hcol k e hk e.1 h₁.le, ← hcol k e hk e.2 h₂.le]
  exact hv

private theorem colorable_grid_iff {R : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < R ∧ e.2 < R) :
    (Graph (grid R E)).Colorable 3 ↔ ∃ f : ℕ → Fin 3, ColProper f E := by
  have h : ∀ x ∈ gridEdges R E, x.1 < (11 * R + 1) * (E.length + 1) ∧
      x.2 < (11 * R + 1) * (E.length + 1) ∧ x.1 ≠ x.2 := fun x hx =>
    ⟨(gridEdges_lt hx).1.trans (gridEdges_lt hx).2, (gridEdges_lt hx).2, (gridEdges_lt hx).1.ne⟩
  change (edgeGraph ((11 * R + 1) * (E.length + 1)) (gridEdges R E)).Colorable 3 ↔ _
  rw [Cslib.Complexity.Karp.colorable_iff_exists_colProper h]
  exact ⟨fun ⟨_, hg⟩ => ⟨_, colProper_of_grid hE hg⟩, fun ⟨_, hf⟩ => ⟨_, colProper_gridColor hf R⟩⟩

/-! ### The grid is computed in polynomial time -/

-- The input is a bit string `y`, whose length bounds the number of rows, and an instance.
private theorem polyRaw_grid :
    PolyRaw fun a : List Bool × GraphColoringInstance => grid (2 * a.1.length) a.2.2.1 := by
  have hR : PolyRaw fun a : List Bool × GraphColoringInstance => 2 * a.1.length :=
    PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.comp (g := fun y : List Bool => y.length) PolyRaw.fst PolyRaw.length)
  have hE : PolyRaw fun a : List Bool × GraphColoringInstance => a.2.2.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hD : PolyRaw fun a : List Bool × GraphColoringInstance => a.2.2.1.length + 1 :=
    PolyRaw.natAdd (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length) hE PolyRaw.length)
      (PolyRaw.const 1)
  have hrows : PolyRaw fun a : List Bool × GraphColoringInstance => List.range (2 * a.1.length) :=
    PolyRaw.range hR (Polynomial.C 2 * Polynomial.X) fun a => by
      have h₁ := PolyRaw.length_le_encode_list a.1
      have h₂ := congrArg List.length (PolyRaw.encode_prod a)
      rw [List.length_append, length_delimit] at h₂
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  -- The cell in row `s.2` of the column of the edge `s.1.2.1`, which has the number `s.1.2.2`.
  have hd : PolyRaw fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      s.1.1.2.2.1.length + 1 :=
    PolyRaw.comp (g := fun a : List Bool × GraphColoringInstance => a.2.2.1.length + 1)
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hD
  have he : PolyRaw fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      s.1.2.1 := PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
  have hk : PolyRaw fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      s.1.2.2 := PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
  have hvertex : ∀ p : ℕ × ℕ, PolyRaw
      fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        vertex (s.1.1.2.2.1.length + 1) s.1.2.2 s.2 p := fun p =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 11) PolyRaw.snd)
      (PolyRaw.const p.1)) hd) (PolyRaw.natAdd hk (PolyRaw.const p.2))
  have hplace : ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)), PolyRaw
      fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        l.map (place (s.1.1.2.2.1.length + 1) s.1.2.2 s.2) := by
    intro l
    induction l with
    | nil => exact PolyRaw.nil
    | cons t l ih => exact PolyRaw.cons (PolyRaw.pair (hvertex t.1) (hvertex t.2)) ih
  have hcell : PolyRaw fun s : ((List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ)) × ℕ =>
      (cellEdges s.1.2.1 s.2).map (place (s.1.1.2.2.1.length + 1) s.1.2.2 s.2) :=
    (PolyRaw.append (hplace crossover) (PolyRaw.append
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp he PolyRaw.fst))
        PolyRaw.natEq) (hplace [equalEdge]) PolyRaw.nil)
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp he PolyRaw.snd))
        PolyRaw.natEq) (hplace [unequalEdge]) PolyRaw.nil))).congr fun s => by
      simp only [cellEdges, List.map_append, decide_eq_true_eq]
      congr 2 <;> split_ifs <;> rfl
  have hedges : PolyRaw fun a : List Bool × GraphColoringInstance =>
      gridEdges (2 * a.1.length) a.2.2.1 :=
    PolyRaw.listFlatMapIdx (h := fun a : List Bool × GraphColoringInstance => a.2.2.1)
      (f := fun a e => (List.range (2 * a.1.length)).flatMap fun i =>
        (cellEdges e.1 i).map (place (a.2.2.1.length + 1) e.2 i)) hE
      (PolyRaw.listFlatMap
        (h := fun p : (List Bool × GraphColoringInstance) × ((ℕ × ℕ) × ℕ) =>
          List.range (2 * p.1.1.length))
        (f := fun p i => (cellEdges p.2.1 i).map (place (p.1.2.2.1.length + 1) p.2.2 i))
        (PolyRaw.comp (g := fun a : List Bool × GraphColoringInstance =>
          List.range (2 * a.1.length)) PolyRaw.fst hrows) hcell)
  exact PolyRaw.pair (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 11) hR)
    (PolyRaw.const 1)) hD) (PolyRaw.pair hedges (PolyRaw.const 3))

/-! ### The reduction -/

-- The unary encoding of a graph is long enough for the rows of the grid.
private theorem length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 2 * es.length ≤ (Cslib.Complexity.Karp.encodeE n es).length := by
  have h := List.length_nsmul_le_sum (es.map fun e =>
    (List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length) 2
      (by simp only [List.mem_map]; rintro _ ⟨e, -, rfl⟩; simp; omega)
  rw [List.length_map, smul_eq_mul] at h
  rw [Cslib.Complexity.Karp.encodeE, List.length_append, List.length_replicate, List.length_cons,
    List.length_flatMap]
  omega

private theorem chromaticNumberK33FreeDec_grid {R : ℕ} {T : GraphColoringInstance}
    (hw : GraphColoring.WellFormed T) (hR : T.1 ≤ R) :
    chromaticNumberK33FreeDec (bitEncode (grid R T.2.1)) = true ↔ (Graph T).Colorable 3 := by
  have hT : ∀ e ∈ T.2.1, e.1 < T.1 ∧ e.2 < T.1 ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hc : (Graph T).Colorable 3 ↔ (Graph (grid R T.2.1)).Colorable 3 :=
    (Cslib.Complexity.Karp.colorable_iff_exists_colProper hT).trans
      (colorable_grid_iff fun e he => ⟨(hT e he).1.trans_le hR, (hT e he).2.1.trans_le hR⟩).symm
  simp only [chromaticNumberK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq, hc]
  exact and_iff_right (wellFormed_grid R T.2.1)

/-- **SAT reduces to CHROMATIC NUMBER for `K₃,₃`-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Johnson, NP-completeness
column (1985), Table 1. -/
public theorem satDec_polyManyOneRed_chromaticNumberK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticNumberK33FreeDec := by
  obtain ⟨F, hF, he⟩ := polyRaw_grid
  refine ⟨fun x => F (delimit (bitEncode (Cslib.Complexity.Karp.reduceCol x)) ++
    GraphColoring.Transducer.convF (Cslib.Complexity.Karp.reduceCol x)),
    (FrameLoop.polyPack
      (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)
      (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
        GraphColoring.Transducer.isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hlen := length_encodeE n es
  have hc := chromaticNumberK33FreeDec_grid (GraphColoring.Hardness.wellFormed_target hb')
    (R := 2 * (Cslib.Complexity.Karp.encodeE n es).length)
    (show n + 3 * es.length ≤ _ by omega)
  have he := he (Cslib.Complexity.Karp.encodeE n es, GraphColoring.Hardness.target n es)
  rw [PolyRaw.encode_pair] at he
  dsimp only at he ⊢
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, h, GraphColoring.Hardness.convF_encodeE,
    he, Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, hc,
    GraphColoring.Hardness.colorable_target_iff hb]
  exact and_iff_right hb'

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free
