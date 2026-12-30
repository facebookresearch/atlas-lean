/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to 3-COLORABILITY on planar Hamiltonian graphs

This module proves `satDec_polyManyOneRed_threeColorabilityPlanarHamiltonian`. The reduction first
applies the reduction of SAT to GRAPH K-COLORABILITY with `K = 3` from `GraphColoring.Hardness`. It
then turns a graph with edge list `(u₁, v₁), …, (uₘ, vₘ)` into a planar Hamiltonian graph that is
3-colorable exactly when the given graph is. The output graph is drawn explicitly, so the map never
has to find an embedding of its input. In particular, the proof does not follow the reduction from
planar 4-regular graphs described in `ThreeColorabilityPlanarHamiltonianDefs`.

## The graph

The *items* are the `K = 2m + 2` numbers `0, u₁, v₁, …, uₘ, vₘ, 0`. The graph is a `K × K` grid of
*cells*, each with eleven vertices `0, …, 10`, plus one edge. The labels `11` and `12` in this
picture of a cell are no new vertices: `11` is vertex `0` of the next cell in the row, and `12` is
vertex `5` of the cell below.

```
    . 5 . . . . .        the path   0-1  1-2  2-3  3-4  4-5  5-6  6-7  7-8  8-9  9-10
    . . . . 7 6 .        inside     0-3  0-4  2-8  2-9  3-7  3-8  5-7  7-9
    . 4 . 3 . . .        to the next cell   6-11  9-11  10-11
    0 . . 8 . . 11       to the cell below  1-12  2-12  10-12
    . . 2 . . . 10
    . . 1 . 9 . .
    . . . . . 12 .
```

* **Colors.** In every proper 3-coloring of a cell, `0` and `11` have the same color, and so do `5`
  and `12`; every pair of colors for `0` and `5` occurs. So row `i` carries one color `x i`, and
  column `j` carries one color `y j`. An extra edge `3-5` forces `x i = y j`, and an extra edge
  `6-9` forces `x i ≠ y j`. The first is present when items `i` and `j` are the same number, in
  particular on the diagonal, and the second when `i` and `j = i + 1` are the two ends of an edge
  of the given graph. The first and the last item are dummies, because the cells at the border of
  the grid lack some neighbors.
* **Hamiltonian cycle.** The vertices `0, …, 10` of a cell form a path in this order, and `10` is
  joined to vertex `0` of the next cell. The rows run alternately to the right and to the left, and
  the last vertex of a row is joined to the first vertex of the row below. The vertices are
  numbered along this path, and an edge between the last and the first vertex closes the cycle.
* **Planarity.** The cells of the even rows are drawn as in the picture, and those of the odd rows
  as its mirror image. The edges that lead from one row to the next lie on the left and the right
  side of the grid. The closing edge runs to the left of the grid, and for this vertex `0` of the
  first cell is moved one unit to the left. Two edges of one cell are compared by a finite
  computation with integers, and other pairs of edges by the lines that separate the cells.

The edge list is written by nested loops over the items, so the closure properties of `PolyRaw` maps
show that the reduction takes polynomial time.

Source: derived here. The use of a planar crossover graph that carries colors across a crossing is
credited to M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph
problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1
(not read; unverified). The works named in the docstring of the theorem are listed in
`ThreeColorabilityPlanarHamiltonianDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian

open GraphColoring (GraphColoringInstance)
open SimpleGraph (Segment)
open Cslib.Complexity.Karp (edgeGraph ColProper colorable_iff_exists_colProper)

/-! ### The cell -/

-- The edges of a cell, smaller label first. The options add the path edge to the next cell (`n`),
-- the other two edges to it when it is in the same row (`r`), the edges to the cell below (`d`),
-- and the edges that force equal (`q`) and different (`u`) colors of the row and the column.
private def cell (n r d q u : Bool) : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
    (2, 8), (3, 8), (7, 9), (2, 9), (3, 7), (5, 7), (0, 3), (0, 4)] ++
  (if n then [(10, 11)] else []) ++ (if r then [(6, 11), (9, 11)] else []) ++
  (if d then [(1, 12), (2, 12), (10, 12)] else []) ++
  (if q then [(3, 5)] else []) ++ (if u then [(6, 9)] else [])

private abbrev full : List (ℕ × ℕ) := cell true true true true true

-- Finite facts about cells, here and below, are checked by evaluation.
private theorem cell_full : ∀ n r d q u, ∀ e ∈ cell n r d q u, e ∈ full := by decide +kernel

private theorem cell_nodup : ∀ n r d q u, (cell n r d q u).Nodup := by decide +kernel

private theorem cell_path : ∀ n r d q u, ∀ s < 10, (s, s + 1) ∈ cell n r d q u := by decide +kernel

private theorem cell_right : ∀ n r d q u, ∀ e ∈ cell n r d q u,
    e.2 = 11 → r = true ∨ e.1 = 10 ∧ n = true := by decide +kernel

private theorem cell_down : ∀ n r d q u, ∀ e ∈ cell n r d q u, e.2 = 12 → d = true := by
  decide +kernel

private theorem cell_base : ∀ q u, ∀ e ∈ cell true true true false false,
    e ∈ cell true true true q u := by decide +kernel

private theorem full_lt : ∀ e ∈ full, e.1 < 11 ∧ e.1 < e.2 ∧ e.2 < 13 := by decide +kernel

private theorem full_zero : ∀ e ∈ full, e.1 = 0 → e.2 < 11 := by decide +kernel

/-! ### Segments with integer ends -/

private def toR (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

-- Twice the signed area of the triangle `ABC`.
private def turn (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

-- A test for segments `AB` and `CD` that meet in common ends only: one of them lies strictly on one
-- side of the line through the other, or it has a common end with it and its other end lies off
-- that line.
private def Apart (A B C D : ℤ × ℤ) : Prop :=
  0 < turn A B C * turn A B D ∨ 0 < turn C D A * turn C D B ∨
    (C = A ∨ C = B) ∧ turn A B D ≠ 0 ∨ (D = A ∨ D = B) ∧ turn A B C ≠ 0

private instance instDecidableApart (A B C D : ℤ × ℤ) : Decidable (Apart A B C D) := by
  unfold Apart; infer_instance

-- The point of `CD` with parameter `r` lies on the line `AB` only if this linear form vanishes.
private theorem turn_eq {A B C D : ℤ × ℤ} {Q : ℝ × ℝ} (h : Q ∈ Segment (toR A) (toR B)) {r : ℝ}
    (h1 : Q.1 = C.1 + r * (D.1 - C.1)) (h2 : Q.2 = C.2 + r * (D.2 - C.2)) :
    (1 - r) * (turn A B C : ℝ) + r * (turn A B D : ℝ) = 0 := by
  obtain ⟨t, -, -, e1, e2⟩ := h
  simp only [toR] at e1 e2
  simp only [turn]
  push_cast
  linear_combination ((B.1 : ℝ) - A.1) * (e2 - h2) - ((B.2 : ℝ) - A.2) * (e1 - h1)

private theorem not_same_sign {c d : ℤ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (h : (1 - r) * (c : ℝ) + r * d = 0) : ¬0 < c * d := by
  intro hcd
  have hcd' : (0 : ℝ) < c * d := by exact_mod_cast hcd
  have h2 : (1 - r) * ((c : ℝ) * c) + r * (c * d) = 0 := by linear_combination (c : ℝ) * h
  have h3 : (0 : ℝ) < c * c := mul_self_pos.2 fun hc => by simp [hc] at hcd'
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 hcd', mul_nonneg (sub_nonneg.2 h1) h3.le]

-- `Q` is a common end of `AB` and `CD`.
private abbrev Common (A B C D Q : ℝ × ℝ) : Prop := (Q = A ∨ Q = B) ∧ (Q = C ∨ Q = D)

private theorem Apart.common {A B C D : ℤ × ℤ} (h : Apart A B C D) {Q : ℝ × ℝ}
    (h1 : Q ∈ Segment (toR A) (toR B)) (h2 : Q ∈ Segment (toR C) (toR D)) :
    Common (toR A) (toR B) (toR C) (toR D) Q := by
  obtain ⟨t, t0, t1, e1, e2⟩ := id h1
  obtain ⟨r, r0, r1, g1, g2⟩ := id h2
  have hr := turn_eq h1 g1 g2
  rcases h with h | h | ⟨h, hd⟩ | ⟨h, hc⟩
  · exact (not_same_sign r0 r1 hr h).elim
  · exact (not_same_sign t0 t1 (turn_eq h2 e1 e2) h).elim
  · have hC : turn A B C = 0 := by rcases h with rfl | rfl <;> simp [turn, mul_comm]
    have hr0 : r = 0 := by simpa [hC, hd] using hr
    have hQ : Q = toR C := by ext <;> simp [g1, g2, hr0]
    exact ⟨by rcases h with rfl | rfl <;> simp [hQ], Or.inl hQ⟩
  · have hD : turn A B D = 0 := by rcases h with rfl | rfl <;> simp [turn, mul_comm]
    have hr1 : r = 1 := by
      have : 1 - r = 0 := by simpa [hD, hc] using hr
      linarith
    have hQ : Q = toR D := by ext <;> simp [g1, g2, hr1]
    exact ⟨by rcases h with rfl | rfl <;> simp [hQ], Or.inr hQ⟩

-- A linear form that is at most `c` at both ends of a segment is at most `c` on the segment, and it
-- is `c` at an inner point only if it is `c` at both ends.
private theorem side {A B : ℤ × ℤ} {q : ℝ × ℝ} (hq : q ∈ Segment (toR A) (toR B)) (a b c : ℤ)
    (hA : a * A.1 + b * A.2 ≤ c) (hB : a * B.1 + b * B.2 ≤ c) :
    a * q.1 + b * q.2 ≤ c ∧ (c ≤ a * q.1 + b * q.2 →
      q = toR A ∧ a * A.1 + b * A.2 = c ∨ q = toR B ∧ a * B.1 + b * B.2 = c ∨
        a * A.1 + b * A.2 = c ∧ a * B.1 + b * B.2 = c) := by
  obtain ⟨t, t0, t1, e1, e2⟩ := hq
  have hA' : (a * A.1 + b * A.2 : ℝ) ≤ c := by exact_mod_cast hA
  have hB' : (a * B.1 + b * B.2 : ℝ) ≤ c := by exact_mod_cast hB
  have e : a * q.1 + b * q.2 =
      (1 - t) * (a * A.1 + b * A.2 : ℝ) + t * (a * B.1 + b * B.2 : ℝ) := by
    rw [e1, e2]; simp only [toR]; ring
  rw [e]
  refine ⟨by nlinarith, fun h => ?_⟩
  rcases t0.eq_or_lt with rfl | t0
  · refine Or.inl ⟨Prod.ext (by simpa using e1) (by simpa using e2), le_antisymm hA ?_⟩
    have : (c : ℝ) ≤ a * A.1 + b * A.2 := by linarith
    exact_mod_cast this
  rcases t1.eq_or_lt with rfl | t1
  · refine Or.inr (Or.inl ⟨Prod.ext (by simpa using e1) (by simpa using e2), le_antisymm hB ?_⟩)
    have : (c : ℝ) ≤ a * B.1 + b * B.2 := by linarith
    exact_mod_cast this
  · have h1 : (c : ℝ) ≤ a * A.1 + b * A.2 := by nlinarith
    have h2 : (c : ℝ) ≤ a * B.1 + b * B.2 := by nlinarith
    exact Or.inr (Or.inr ⟨le_antisymm hA (by exact_mod_cast h1),
      le_antisymm hB (by exact_mod_cast h2)⟩)

/-! ### The drawing of a cell -/

-- The position of a label in the square `[0, 6] × [0, 6]`, second coordinate downwards, as in the
-- picture above. With `m`, vertex `0` is moved one unit to the left.
private def spot (m : Bool) : ℕ → ℤ × ℤ
  | 0 => (if m then -1 else 0, 3)
  | 1 => (2, 5)
  | 2 => (2, 4)
  | 3 => (3, 2)
  | 4 => (1, 2)
  | 5 => (1, 0)
  | 6 => (5, 1)
  | 7 => (4, 1)
  | 8 => (3, 3)
  | 9 => (4, 5)
  | 10 => (6, 4)
  | 11 => (6, 3)
  | _ => (5, 6)

-- Two edges of a cell meet in common ends only.
private theorem spots_apart : ∀ m, ∀ e ∈ full, ∀ f ∈ full, e ≠ f →
    Apart (spot m e.1) (spot m e.2) (spot m f.1) (spot m f.2) := by decide +kernel

private theorem spot_moved : ∀ m m', ∀ s < 11, s ≠ 0 → spot m s = spot m' s := by decide +kernel

-- The position of a vertex in its row and its height determine its label.
private theorem spot_mod : ∀ m m', ∀ s < 11, ∀ s' < 11, (spot m s).2 = (spot m' s').2 →
    ((spot m s).1 - (spot m' s').1) % 6 = 0 → s = s' ∧ (spot m s).1 = (spot m' s').1 := by
  decide +kernel

private theorem spot_height : ∀ m, ∀ s < 11, 0 ≤ (spot m s).2 ∧ (spot m s).2 < 6 := by
  decide +kernel

-- The ends of an edge on the right and lower sides of the square.
private theorem high : ∀ m, ∀ e ∈ full, (spot m e.1).1 ≤ 6 ∧ (spot m e.2).1 ≤ 6 ∧
    (spot m e.1).2 ≤ 6 ∧ (spot m e.2).2 ≤ 6 ∧ ¬((spot m e.1).2 = 6 ∧ (spot m e.2).2 = 6) ∧
    ((spot m e.1).1 = 6 → (spot m e.1).2 = 4) ∧
    ((spot m e.2).1 = 6 → (spot m e.2).2 = if e.2 = 11 then 3 else 4) ∧
    ((spot m e.1).1 = 6 → (spot m e.2).1 = 6 → e.2 = 11) := by decide +kernel

-- The ends of an edge on the left and upper sides of the square.
private theorem low : ∀ e ∈ full, 0 ≤ (spot false e.1).1 ∧ 0 ≤ (spot false e.2).1 ∧
    0 ≤ (spot false e.1).2 ∧ 0 ≤ (spot false e.2).2 ∧
    ¬((spot false e.1).2 = 0 ∧ (spot false e.2).2 = 0) ∧
    ¬((spot false e.1).1 = 0 ∧ (spot false e.2).1 = 0) ∧
    ((spot false e.1).1 = 0 → (spot false e.1).2 = 3) ∧
    ((spot false e.2).1 = 0 → (spot false e.2).2 = 3) := by decide +kernel

-- Only the moved vertex lies to the left of the square.
private theorem far : ∀ m, ∀ e ∈ full, (m = false ∨ e.1 ≠ 0) →
    0 ≤ (spot m e.1).1 ∧ 0 ≤ (spot m e.2).1 := by decide +kernel

-- The other ends of the edges at the moved vertex.
private theorem near : ∀ e ∈ full, e.1 = 0 → 1 ≤ (spot true e.2).1 ∧ (spot true e.2).2 ≤ 5 := by
  decide +kernel

section

variable {m : Bool} {e : ℕ × ℕ} {q : ℝ × ℝ}

-- An edge meets the lower side of the square in an end only.
private theorem lower_side (he : e ∈ full)
    (hq : q ∈ Segment (toR (spot m e.1)) (toR (spot m e.2))) :
    q.2 ≤ 6 ∧ (6 ≤ q.2 → q = toR (spot m e.1) ∨ q = toR (spot m e.2)) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := high m e he
  obtain ⟨h, h'⟩ := side hq 0 1 6 (by omega) (by omega)
  norm_num at h h'
  refine ⟨h, fun h6 => ?_⟩
  rcases h' h6 with ⟨h, -⟩ | ⟨h, -⟩ | h
  exacts [Or.inl h, Or.inr h, (h3 h).elim]

-- An edge meets the upper side of the square in an end only.
private theorem upper_side (he : e ∈ full)
    (hq : q ∈ Segment (toR (spot false e.1)) (toR (spot false e.2))) :
    0 ≤ q.2 ∧ (q.2 ≤ 0 → q = toR (spot false e.1) ∨ q = toR (spot false e.2)) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := low e he
  obtain ⟨h, h'⟩ := side hq 0 (-1) 0 (by omega) (by omega)
  norm_num at h h'
  refine ⟨h, fun h0 => ?_⟩
  rcases h' h0 with ⟨h, -⟩ | ⟨h, -⟩ | h
  exacts [Or.inl h, Or.inr h, (h3 h).elim]

-- An edge meets the left side of the square in vertex `0` only.
private theorem left_side (he : e ∈ full)
    (hq : q ∈ Segment (toR (spot false e.1)) (toR (spot false e.2))) :
    0 ≤ q.1 ∧ (q.1 ≤ 0 → (q = toR (spot false e.1) ∨ q = toR (spot false e.2)) ∧ q.2 = 3) := by
  obtain ⟨h1, h2, -, -, -, h3, h4, h5⟩ := low e he
  obtain ⟨h, h'⟩ := side hq (-1) 0 0 (by omega) (by omega)
  norm_num at h h'
  refine ⟨h, fun h0 => ?_⟩
  rcases h' h0 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | hx
  · exact ⟨Or.inl rfl, by simp [toR, h4 hx]⟩
  · exact ⟨Or.inr rfl, by simp [toR, h5 hx]⟩
  · exact (h3 hx).elim

-- An edge meets the right side of the square in `10` or `11` only, unless it joins them.
private theorem right_side (he : e ∈ full)
    (hq : q ∈ Segment (toR (spot m e.1)) (toR (spot m e.2))) :
    q.1 ≤ 6 ∧ (6 ≤ q.1 → (q.2 = 3 ∨ e.2 ≠ 11) →
      (q = toR (spot m e.1) ∨ q = toR (spot m e.2)) ∧ (e.2 ≠ 11 → q.2 = 4)) := by
  obtain ⟨h1, h2, -, -, -, h3, h4, h5⟩ := high m e he
  obtain ⟨h, h'⟩ := side hq 1 0 6 (by omega) (by omega)
  norm_num at h h'
  refine ⟨h, fun h6 h11 => ?_⟩
  rcases h' h6 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨h7, h8⟩
  · exact ⟨Or.inl rfl, fun _ => by simp [toR, h3 hx]⟩
  · exact ⟨Or.inr rfl, fun hn => by simp [toR, h4 hx, hn]⟩
  · have h9 := h5 h7 h8
    have h10 := h4 h8
    rw [ite_eq_left h9] at h10
    refine ⟨Or.inr (Prod.ext ?_ ?_), fun hn => (hn h9).elim⟩
    · simp [toR, h8, le_antisymm h h6]
    · simp [toR, h10, h11.resolve_right (not_not.2 h9)]

end

/-! ### The drawing of the grid -/

-- The first coordinate counted from the side at which the row is entered: odd rows run leftwards.
private def row (K i : ℕ) (x : ℝ) : ℝ := if i % 2 = 0 then x else 6 * K - x

private theorem row_row (K i : ℕ) (x : ℝ) : row K i (row K i x) = x := by
  simp only [row]
  split_ifs <;> ring

private theorem row_congr {i i' : ℕ} (h : i % 2 = i' % 2) (K : ℕ) (x : ℝ) :
    row K i x = row K i' x := by
  simp only [row, h]

private theorem row_mirror {i i' : ℕ} (h : i % 2 ≠ i' % 2) (K : ℕ) (x : ℝ) :
    row K i' x = 6 * K - row K i x := by
  rcases (by omega : i % 2 = 0 ∧ i' % 2 = 1 ∨ i % 2 = 1 ∧ i' % 2 = 0) with h | h <;> simp [row, h]

-- Coordinates in the square of the cell at position `p` of row `i`.
private def loc (K i p : ℕ) (Q : ℝ × ℝ) : ℝ × ℝ := (row K i Q.1 - 6 * p, Q.2 - 6 * i)

private theorem loc_mem {K i p : ℕ} {A B Q : ℝ × ℝ} (h : Q ∈ Segment A B) :
    loc K i p Q ∈ Segment (loc K i p A) (loc K i p B) := by
  obtain ⟨t, t0, t1, e1, e2⟩ := h
  refine ⟨t, t0, t1, ?_, ?_⟩
  · simp only [loc, row, e1]
    split_ifs <;> ring
  · simp only [loc, e2]
    ring

private theorem loc_inj {K i p : ℕ} {A B : ℝ × ℝ} (h : loc K i p A = loc K i p B) : A = B := by
  simp only [loc, Prod.mk.injEq] at h
  refine Prod.ext ?_ (by linarith [h.2])
  rw [← row_row K i A.1, ← row_row K i B.1, sub_left_injective h.1]

-- `AB` is the edge `e` of the cell at position `p` of row `i`.
private structure Tile (K i p : ℕ) (e : ℕ × ℕ) (A B : ℝ × ℝ) : Prop where
  hi : i < K
  hp : p < K
  he : e ∈ full
  hr : e.2 = 11 → p + 1 < K
  hA : loc K i p A = toR (spot (decide (i = 0 ∧ p = 0)) e.1)
  hB : loc K i p B = toR (spot (decide (i = 0 ∧ p = 0)) e.2)

-- `AB` joins the last vertex of row `i` to the first vertex of the next row.
private structure Bend (K i : ℕ) (A B : ℝ × ℝ) : Prop where
  hi : i + 1 < K
  hA : row K i A.1 = 6 * K ∧ A.2 = 6 * i + 4
  hB : row K i B.1 = 6 * K ∧ B.2 = 6 * i + 9

-- `AB` is the edge between the first and the last vertex of the grid.
private structure Last (K : ℕ) (A B : ℝ × ℝ) : Prop where
  hA : A = (-1, 3)
  hB : B = (0, (6 * K - 2 : ℝ))

private inductive Kind (K : ℕ) (A B : ℝ × ℝ) : Prop
  | tile {i p : ℕ} {e : ℕ × ℕ} (h : Tile K i p e A B)
  | bend {i : ℕ} (h : Bend K i A B)
  | last (h : Last K A B)

section

variable {K i p i' p' : ℕ} {e e' : ℕ × ℕ} {A B C D Q : ℝ × ℝ}

private theorem Tile.mem (h : Tile K i p e A B) (hQ : Q ∈ Segment A B) :
    loc K i p Q ∈ Segment (toR (spot (decide (i = 0 ∧ p = 0)) e.1))
      (toR (spot (decide (i = 0 ∧ p = 0)) e.2)) := by
  rw [← h.hA, ← h.hB]
  exact loc_mem hQ

private theorem Tile.ends (h : Tile K i p e A B)
    (hQ : loc K i p Q = toR (spot (decide (i = 0 ∧ p = 0)) e.1) ∨
      loc K i p Q = toR (spot (decide (i = 0 ∧ p = 0)) e.2)) : Q = A ∨ Q = B := by
  rw [← h.hA, ← h.hB] at hQ
  exact hQ.imp loc_inj loc_inj

-- Edges of different cells meet in common ends only: the cells are separated by a horizontal or a
-- vertical line, which such an edge meets in an end.
private theorem Tile.common_tile (h : Tile K i p e A B) (h' : Tile K i' p' e' C D)
    (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) (hlt : i < i' ∨ i = i' ∧ p < p') :
    Common A B C D Q := by
  have q1 := h.mem h1
  have q2 := h'.mem h2
  have hE := h'.ends (Q := Q)
  rw [decide_eq_false (by omega : ¬(i' = 0 ∧ p' = 0))] at q2 hE
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · obtain ⟨a1, a2⟩ := lower_side h.he q1
    obtain ⟨b1, b2⟩ := upper_side h'.he q2
    have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
    simp only [loc] at a1 b1
    exact ⟨h.ends (a2 (by simp only [loc]; linarith)), hE (b2 (by simp only [loc]; linarith))⟩
  · obtain ⟨a1, a2⟩ := right_side h.he q1
    obtain ⟨b1, b2⟩ := left_side h'.he q2
    have hc : (p : ℝ) + 1 ≤ p' := by exact_mod_cast hlt
    simp only [loc] at a1 b1
    obtain ⟨b3, b4⟩ := b2 (by simp only [loc]; linarith)
    exact ⟨h.ends (a2 (by simp only [loc]; linarith) (Or.inl (by simpa only [loc] using b4))).1,
      hE b3⟩

private theorem Bend.mem (h : Bend K i A B) (hQ : Q ∈ Segment A B) :
    row K i Q.1 = 6 * K ∧ 6 * i + 4 ≤ Q.2 ∧ Q.2 ≤ 6 * i + 9 ∧
      (Q.2 = 6 * i + 4 → Q = A) ∧ (Q.2 = 6 * i + 9 → Q = B) := by
  obtain ⟨-, ⟨a1, a2⟩, b1, b2⟩ := h
  obtain ⟨t, t0, t1, e1, e2⟩ := hQ
  have hAB : A.1 = B.1 := by rw [← row_row K i A.1, ← row_row K i B.1, a1, b1]
  have hQ : Q.1 = A.1 := by rw [e1, hAB]; ring
  rw [a2, b2] at e2
  exact ⟨hQ ▸ a1, by linarith, by linarith, fun h => Prod.ext hQ (h.trans a2.symm),
    fun h => Prod.ext (hQ.trans hAB) (h.trans b2.symm)⟩

-- An edge between two rows runs along the left or the right side of the grid, where edges of cells
-- have ends only.
private theorem Bend.common_tile (h : Bend K i A B) (h' : Tile K i' p' e' C D)
    (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) : Common A B C D Q := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.mem h1
  have q2 := h'.mem h2
  have hE := h'.ends (Q := Q)
  have hp' : (p' : ℝ) + 1 ≤ K := by exact_mod_cast h'.hp
  by_cases hpar : i % 2 = i' % 2
  · rw [row_congr hpar] at r1
    obtain ⟨a1, a2⟩ := right_side h'.he q2
    have hK : (K : ℝ) ≤ p' + 1 := by simp only [loc, r1] at a1; linarith
    have hn : e'.2 ≠ 11 := fun h => by
      have h3 := h'.hr h
      have h4 : K ≤ p' + 1 := by exact_mod_cast hK
      omega
    obtain ⟨a3, a4⟩ := a2 (by simp only [loc, r1]; linarith) (Or.inr hn)
    have a5 := a4 hn
    simp only [loc] at a5
    have hi1 : 6 * i ≤ 6 * i' := by exact_mod_cast (by linarith : (6 * i : ℝ) ≤ 6 * i')
    have hi2 : 6 * i' ≤ 6 * i + 5 := by exact_mod_cast (by linarith : (6 * i' : ℝ) ≤ 6 * i + 5)
    obtain rfl : i' = i := by omega
    exact ⟨Or.inl (r4 (by linarith)), hE a3⟩
  · have r6 : row K i' Q.1 = 0 := by rw [row_mirror hpar, r1, sub_self]
    have hi' : ¬(i' = 0 ∧ p' = 0) := by
      rintro ⟨rfl, -⟩
      have h3 := (lower_side h'.he q2).1
      have h4 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      simp only [loc, Nat.cast_zero, mul_zero, sub_zero] at h3
      linarith
    rw [decide_eq_false hi'] at q2 hE
    obtain ⟨a3, a4⟩ := (left_side h'.he q2).2
      (by simp only [loc, r6]; linarith [(Nat.cast_nonneg p' : (0 : ℝ) ≤ p')])
    simp only [loc] at a4
    have hi1 : 6 * i + 1 ≤ 6 * i' := by exact_mod_cast (by linarith : (6 * i + 1 : ℝ) ≤ 6 * i')
    have hi2 : 6 * i' ≤ 6 * i + 6 := by exact_mod_cast (by linarith : (6 * i' : ℝ) ≤ 6 * i + 6)
    obtain rfl : i' = i + 1 := by omega
    push_cast at a4
    exact ⟨Or.inr (r5 (by linarith)), hE a3⟩

private theorem Bend.eq (hK : 0 < K) (h : Bend K i A B) (h' : Bend K i' C D)
    (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) : A = C ∧ B = D := by
  obtain ⟨r1, r2, r3, -, -⟩ := h.mem h1
  obtain ⟨s1, s2, s3, -, -⟩ := h'.mem h2
  by_cases hpar : i % 2 = i' % 2
  · have h3 : 6 * i ≤ 6 * i' + 5 := by exact_mod_cast (by linarith : (6 * i : ℝ) ≤ 6 * i' + 5)
    have h4 : 6 * i' ≤ 6 * i + 5 := by exact_mod_cast (by linarith : (6 * i' : ℝ) ≤ 6 * i + 5)
    obtain rfl : i = i' := by omega
    refine ⟨Prod.ext ?_ (h.hA.2.trans h'.hA.2.symm), Prod.ext ?_ (h.hB.2.trans h'.hB.2.symm)⟩
    · rw [← row_row K i A.1, ← row_row K i C.1, h.hA.1, h'.hA.1]
    · rw [← row_row K i B.1, ← row_row K i D.1, h.hB.1, h'.hB.1]
  · have : (0 : ℝ) < K := by exact_mod_cast hK
    rw [row_mirror hpar, r1] at s1
    linarith

private theorem Last.mem (h : Last K A B) (hQ : Q ∈ Segment A B) :
    Q.1 ≤ 0 ∧ (0 ≤ Q.1 → Q = B ∧ Q.1 = 0 ∧ Q.2 = 6 * K - 2) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨t, t0, t1, e1, e2⟩ := hQ
  simp only at e1 e2
  refine ⟨by linarith, fun h => ?_⟩
  obtain rfl : t = 1 := by linarith
  have h1 : Q.1 = 0 := by linarith
  have h2 : Q.2 = 6 * K - 2 := by linarith
  exact ⟨Prod.ext h1 h2, h1, h2⟩

-- The closing edge lies to the left of the grid, up to its lower end.
private theorem Last.common_tile (hK : 2 ≤ K) (hK2 : K % 2 = 0) (h : Last K A B)
    (h' : Tile K i p e C D) (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) :
    Common A B C D Q := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hp' : (p : ℝ) + 1 ≤ K := by exact_mod_cast h'.hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have q2 := h'.mem h2
  by_cases hm : decide (i = 0 ∧ p = 0) = false ∨ e.1 ≠ 0
  · -- The cell lies in the half-plane to the right of the grid's left side.
    obtain ⟨s1, s2⟩ := far _ e h'.he hm
    have hx := (side q2 (-1) 0 0 (by omega) (by omega)).1
    norm_num at hx
    obtain ⟨a1, a2⟩ := right_side h'.he q2
    obtain ⟨b1, -⟩ := lower_side h'.he q2
    have hx0 : 0 ≤ Q.1 := by
      simp only [loc, row] at hx a1
      split_ifs at hx a1 <;> linarith
    obtain ⟨c3, c4, c5⟩ := (h.mem h1).2 hx0
    have hi1 : 6 * K ≤ 6 * i + 8 := by
      have : (6 * K : ℝ) ≤ 6 * i + 8 := by simp only [loc] at b1; linarith
      exact_mod_cast this
    have hi2 := h'.hi
    have hodd : ¬i % 2 = 0 := by omega
    simp only [loc, row, ite_eq_right hodd, c4] at a1
    have hKp : K ≤ p + 1 := by exact_mod_cast (by linarith : (K : ℝ) ≤ p + 1)
    have hn : e.2 ≠ 11 := fun h => by have := h'.hr h; omega
    exact ⟨Or.inr c3, h'.ends
      (a2 (by simp only [loc, row, ite_eq_right hodd, c4]; linarith) (Or.inr hn)).1⟩
  · -- The two edges start at the moved vertex in different directions.
    push Not at hm
    obtain ⟨hm, he1⟩ := hm
    simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨n1, n2⟩ := near e h'.he he1
    have hC : C = (-1, 3) := by simpa [loc, row, he1, spot, toR] using h'.hA
    have hD : D = toR (spot true e.2) := by simpa [loc, row] using h'.hB
    have n1' : (1 : ℝ) ≤ D.1 := by rw [hD]; simp only [toR]; exact_mod_cast n1
    have n2' : D.2 ≤ 5 := by rw [hD]; simp only [toR]; exact_mod_cast n2
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, -, -, e1, e2⟩ := h1
    obtain ⟨r, -, -, g1, g2⟩ := h2
    subst hC
    simp only at e1 e2 g1 g2
    have ht : t = r * (D.1 + 1) := by linarith
    have hs : r * ((D.1 + 1) * (6 * K - 5) - (D.2 - 3)) = 0 := by
      have : t * (6 * K - 5) = r * (D.2 - 3) := by linarith
      rw [ht] at this
      linarith
    have hpos : 0 < (D.1 + 1) * (6 * K - 5) - (D.2 - 3) := by nlinarith
    have hr0 : r = 0 := (mul_eq_zero.1 hs).resolve_right hpos.ne'
    have hQ : Q = (-1, 3) := Prod.ext (by rw [g1, hr0]; simp) (by rw [g2, hr0]; simp)
    exact ⟨Or.inl hQ, Or.inl hQ⟩

private theorem Last.not_bend (hK : 2 ≤ K) (hK2 : K % 2 = 0) (h : Last K A B) (h' : Bend K i C D)
    (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) : False := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨r1, -, r3, -, -⟩ := h'.mem h2
  obtain ⟨c1, c2⟩ := h.mem h1
  simp only [row] at r1
  split_ifs at r1 with hpar
  · linarith
  · obtain ⟨-, -, c5⟩ := c2 (by linarith)
    have : 6 * K ≤ 6 * i + 11 := by exact_mod_cast (by linarith : (6 * K : ℝ) ≤ 6 * i + 11)
    have := h'.hi
    omega

-- Two different edges of the drawing meet in common ends only.
private theorem Kind.common (hK : 2 ≤ K) (hK2 : K % 2 = 0) (h : Kind K A B) (h' : Kind K C D)
    (hne : ¬(A = C ∧ B = D)) (h1 : Q ∈ Segment A B) (h2 : Q ∈ Segment C D) :
    Common A B C D Q := by
  rcases h with @⟨i, p, e, h⟩ | h | h <;> rcases h' with @⟨i', p', e', h'⟩ | h' | h'
  · rcases lt_trichotomy i i' with hi | rfl | hi
    · exact h.common_tile h' h1 h2 (Or.inl hi)
    · rcases lt_trichotomy p p' with hp | rfl | hp
      · exact h.common_tile h' h1 h2 (Or.inr ⟨rfl, hp⟩)
      · have hee : e ≠ e' := by
          rintro rfl
          exact hne ⟨loc_inj (h.hA.trans h'.hA.symm), loc_inj (h.hB.trans h'.hB.symm)⟩
        exact ((spots_apart _ e h.he e' h'.he hee).common (h.mem h1) (h'.mem h2)).imp h.ends h'.ends
      · exact (h'.common_tile h h2 h1 (Or.inr ⟨rfl, hp⟩)).symm
    · exact (h'.common_tile h h2 h1 (Or.inl hi)).symm
  · exact (h'.common_tile h h2 h1).symm
  · exact (h'.common_tile hK hK2 h h2 h1).symm
  · exact h.common_tile h' h1 h2
  · exact (hne (h.eq (by omega) h' h1 h2)).elim
  · exact (h'.not_bend hK hK2 h h2 h1).elim
  · exact h.common_tile hK hK2 h' h1 h2
  · exact (h.not_bend hK hK2 h' h1 h2).elim
  · exact (hne ⟨h.hA.trans h'.hA.symm, h.hB.trans h'.hB.symm⟩).elim

end

/-! ### The vertices and edges of the grid -/

-- The vertex with label `s` of the cell at position `p` of row `i`. The cell below it is at
-- position `K - 1 - p` of the next row.
private def site (K i p s : ℕ) : ℕ :=
  if s = 12 then 11 * ((i + 1) * K + (K - 1 - p)) + 5 else 11 * (i * K + p) + s

-- Edges, smaller vertex first. The tests `q` and `u` choose the cells with the two extra edges.
private inductive IsEdge (K : ℕ) (q u : ℕ → ℕ → Bool) : ℕ → ℕ → Prop
  | last : IsEdge K q u 0 (11 * (K * K) - 1)
  | tile (i p : ℕ) (e : ℕ × ℕ) (hi : i < K) (hp : p < K)
      (he : e ∈ cell (decide (i * K + p + 1 < K * K)) (decide (p + 1 < K)) (decide (i + 1 < K))
        (q i p) (u i p)) : IsEdge K q u (site K i p e.1) (site K i p e.2)

section

variable {K i p s : ℕ}

private theorem site_eq (hs : s ≠ 12) : site K i p s = 11 * (i * K + p) + s := by
  rw [site, ite_eq_right hs]

private theorem site_right : site K i p 11 = 11 * (i * K + (p + 1)) + 0 := by
  rw [site_eq (by omega)]; omega

private theorem site_turn (hp : p + 1 = K) : site K i p 11 = 11 * ((i + 1) * K + 0) + 0 := by
  have h : (i + 1) * K = i * K + K := by ring
  rw [site_eq (by omega)]; omega

private theorem site_last (hK : 0 < K) :
    11 * (K * K) - 1 = 11 * ((K - 1) * K + (K - 1)) + 10 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have h : (k + 1) * (k + 1) = k * (k + 1) + k + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private theorem cell_bound (hi : i < K) (hp : p < K) : i * K + p + 1 ≤ K * K := by
  have h1 : (i + 1) * K ≤ K * K := Nat.mul_le_mul_right K hi
  have h2 : (i + 1) * K = i * K + K := by ring
  omega

-- The row, the position and the label of a vertex.
private theorem div_site (hp : p < K) (hs : s < 11) :
    (11 * (i * K + p) + s) / 11 / K = i ∧ (11 * (i * K + p) + s) / 11 % K = p ∧
      (11 * (i * K + p) + s) % 11 = s := by
  have h : (11 * (i * K + p) + s) / 11 = i * K + p := by omega
  rw [h, Nat.mul_comm i K, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hp,
    Nat.mod_eq_of_lt hp]
  exact ⟨rfl, rfl, by omega⟩

-- Where the larger end of an edge lies: in the cell, in the next cell of the row, in the cell
-- below, or at the start of the next row.
private theorem edge_cases (hi : i < K) (hp : p < K) {q u : Bool} {e : ℕ × ℕ}
    (he : e ∈ cell (decide (i * K + p + 1 < K * K)) (decide (p + 1 < K)) (decide (i + 1 < K)) q u) :
    e.2 < 11 ∨ e.2 = 11 ∧ p + 1 < K ∨ e.2 = 12 ∧ i + 1 < K ∨
      e = (10, 11) ∧ p + 1 = K ∧ i + 1 < K := by
  obtain ⟨-, -, h13⟩ := full_lt e (cell_full _ _ _ _ _ e he)
  by_cases h11 : e.2 = 11
  · by_cases hr : p + 1 < K
    · exact Or.inr (Or.inl ⟨h11, hr⟩)
    · obtain ⟨h10, hn⟩ : e.1 = 10 ∧ i * K + p + 1 < K * K := by
        simpa [hr] using cell_right _ _ _ _ _ e he h11
      refine Or.inr (Or.inr (Or.inr ⟨Prod.ext h10 h11, by omega, ?_⟩))
      by_contra hc
      obtain rfl : K = i + 1 := by omega
      have : (i + 1) * (i + 1) = i * (i + 1) + (i + 1) := by ring
      omega
  · by_cases h12 : e.2 = 12
    · exact Or.inr (Or.inr (Or.inl ⟨h12, by simpa using cell_down _ _ _ _ _ e he h12⟩))
    · exact Or.inl (by omega)

private theorem IsEdge.bounds (hK : 2 ≤ K) {q u : ℕ → ℕ → Bool} {a b : ℕ} (h : IsEdge K q u a b) :
    a < b ∧ b < 11 * (K * K) := by
  rcases h with - | ⟨i, p, e, hi, hp, he⟩
  · have : 2 * 2 ≤ K * K := Nat.mul_le_mul hK hK
    omega
  · obtain ⟨h1, h2, -⟩ := full_lt e (cell_full _ _ _ _ _ e he)
    have hb := cell_bound hi hp
    rw [site_eq (by omega : e.1 ≠ 12)]
    rcases edge_cases hi hp he with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
    · rw [site_eq (by omega)]
      omega
    · have hb' := cell_bound hi h'
      rw [h, site_right]
      omega
    · have hb' := cell_bound h' (by omega : K - 1 - p < K)
      have h4 : (i + 1) * K = i * K + K := by ring
      rw [h, site, ite_eq_left rfl]
      omega
    · have hb' := cell_bound h'' (by omega : 0 < K)
      have h4 : (i + 1) * K = i * K + K := by ring
      rw [h, site_turn h']
      omega

end

/-! ### Planarity -/

-- The position of a vertex.
private noncomputable def draw (K v : ℕ) : ℝ × ℝ :=
  (row K (v / 11 / K) (6 * (v / 11 % K : ℕ) + (spot (decide (v = 0)) (v % 11)).1),
    6 * (v / 11 / K : ℕ) + (spot (decide (v = 0)) (v % 11)).2)

section

variable {K i p s : ℕ}

private theorem draw_eq (hp : p < K) (hs : s < 11) : draw K (11 * (i * K + p) + s) =
    (row K i (6 * p + (spot (decide (i = 0 ∧ p = 0)) s).1),
      (6 * i + (spot (decide (i = 0 ∧ p = 0)) s).2 : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := div_site (i := i) hp hs
  have h4 : spot (decide (11 * (i * K + p) + s = 0)) s = spot (decide (i = 0 ∧ p = 0)) s := by
    rcases eq_or_ne s 0 with rfl | h
    · congr 1
      rw [decide_eq_decide]
      constructor
      · intro h
        have h5 : i * K = 0 ∧ p = 0 := by omega
        exact ⟨(Nat.mul_eq_zero.1 h5.1).resolve_right (by omega), h5.2⟩
      · rintro ⟨rfl, rfl⟩
        simp
    · exact spot_moved _ _ s hs h
  rw [draw, h1, h2, h3, h4]

private theorem row_succ (x : ℝ) : row K i (row K (i + 1) x) = 6 * K - x := by
  rw [row_mirror (by omega : (i + 1) % 2 ≠ i % 2), row_row]

private theorem loc_draw (hp : p < K) (hs : s < 11 ∨ s = 11 ∧ p + 1 < K ∨ s = 12 ∧ i + 1 < K) :
    loc K i p (draw K (site K i p s)) = toR (spot (decide (i = 0 ∧ p = 0)) s) := by
  rcases hs with hs | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · rw [site_eq (by omega), draw_eq hp hs]
    simp only [loc, row_row, toR]
    ext <;> simp
  · rw [site_right, draw_eq hs (by omega), decide_eq_false (by omega : ¬(i = 0 ∧ p + 1 = 0))]
    simp only [loc, row_row, toR, spot]
    ext <;> push_cast <;> simp; ring
  · rw [site, ite_eq_left rfl, draw_eq (by omega) (by omega),
      decide_eq_false (by omega : ¬(i + 1 = 0 ∧ K - 1 - p = 0))]
    have hc : ((K - 1 - p : ℕ) : ℝ) = K - 1 - p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    simp only [loc, row_succ, toR, spot, hc]
    ext <;> push_cast <;> ring

private theorem IsEdge.kind (hK : 2 ≤ K) (hK2 : K % 2 = 0) {q u : ℕ → ℕ → Bool} {a b : ℕ}
    (h : IsEdge K q u a b) : Kind K (draw K a) (draw K b) := by
  have hc : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rcases h with - | ⟨i, p, e, hi, hp, he⟩
  · refine .last ⟨?_, ?_⟩
    · have := draw_eq (K := K) (i := 0) (p := 0) (s := 0) (by omega) (by omega)
      simpa [row, spot] using this
    · have hodd : ¬(K - 1) % 2 = 0 := by omega
      rw [site_last (by omega), draw_eq (by omega) (by omega)]
      simp only [row, ite_eq_right hodd, spot, hc]
      ext <;> push_cast <;> ring
  · have hf := cell_full _ _ _ _ _ e he
    have h1 := (full_lt e hf).1
    have tile : (e.2 = 11 → p + 1 < K) → (e.2 < 11 ∨ e.2 = 11 ∧ p + 1 < K ∨ e.2 = 12 ∧ i + 1 < K) →
        Kind K (draw K (site K i p e.1)) (draw K (site K i p e.2)) := fun hr h =>
      .tile ⟨hi, hp, hf, hr, loc_draw hp (Or.inl h1), loc_draw hp h⟩
    rcases edge_cases hi hp he with h | h | h | ⟨rfl, hp', hi'⟩
    · exact tile (fun h' => by omega) (Or.inl h)
    · exact tile (fun _ => h.2) (Or.inr (Or.inl h))
    · exact tile (fun h' => by omega) (Or.inr (Or.inr h))
    · obtain rfl : p = K - 1 := by omega
      refine .bend ⟨hi', ?_, ?_⟩
      · rw [site_eq (by omega), draw_eq hp (by omega)]
        simp only [row_row, spot, hc]
        constructor <;> push_cast <;> ring
      · rw [site_turn hp', draw_eq (by omega) (by omega),
          decide_eq_false (by omega : ¬(i + 1 = 0 ∧ 0 = 0))]
        simp only [row_succ, spot]
        constructor <;> push_cast <;> ring

private theorem draw_inj {v w : ℕ} (h : draw K v = draw K w) : v = w := by
  have hcast : ∀ {i j : ℕ} {x y : ℤ}, (6 * i + x : ℝ) = 6 * j + y → 6 * (i : ℤ) + x = 6 * j + y :=
    fun h => Int.cast_injective (α := ℝ) (by push_cast; exact h)
  simp only [draw, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  generalize decide (v = 0) = m at h1 h2
  generalize decide (w = 0) = m' at h1 h2
  have hs : v % 11 < 11 := Nat.mod_lt _ (by omega)
  have hs' : w % 11 < 11 := Nat.mod_lt _ (by omega)
  obtain ⟨a1, a2⟩ := spot_height m _ hs
  obtain ⟨b1, b2⟩ := spot_height m' _ hs'
  have h3 := hcast h2
  have hi : v / 11 / K = w / 11 / K := by omega
  have h4 := congrArg (row K (w / 11 / K)) h1
  rw [hi, row_row, row_row] at h4
  have h5 := hcast h4
  obtain ⟨h6, h7⟩ := spot_mod m m' _ hs _ hs' (by omega) (by omega)
  have hp : v / 11 % K = w / 11 % K := by omega
  have hq : v / 11 = w / 11 := by
    rw [← Nat.div_add_mod (v / 11) K, ← Nat.div_add_mod (w / 11) K, hi, hp]
  omega

private theorem isPlanar_of_isEdge (hK : 2 ≤ K) (hK2 : K % 2 = 0) {q u : ℕ → ℕ → Bool}
    {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, IsEdge K q u e.1 e.2) (n : ℕ) :
    (edgeGraph n es).IsPlanar := by
  have flip : ∀ {A B Q : ℝ × ℝ}, Q ∈ Segment A B → Q ∈ Segment B A := by
    rintro A B Q ⟨t, t0, t1, e1, e2⟩
    exact ⟨1 - t, by linarith, by linarith, by linear_combination e1, by linear_combination e2⟩
  -- `Kind.common` for edges given by their vertices.
  have key : ∀ {a b c d : ℕ}, (a, b) ∈ es → (c, d) ∈ es → ¬(a = c ∧ b = d) →
      ∀ {Q}, Q ∈ Segment (draw K a) (draw K b) → Q ∈ Segment (draw K c) (draw K d) →
        Common (draw K a) (draw K b) (draw K c) (draw K d) Q := fun h h' hne _ h1 h2 =>
    ((hes _ h).kind hK hK2).common hK hK2 ((hes _ h').kind hK hK2)
      (fun h => hne ⟨draw_inj h.1, draw_inj h.2⟩) h1 h2
  have hinj : Function.Injective fun v : Fin n => draw K v := fun v w h => Fin.ext (draw_inj h)
  refine Or.inr ⟨fun v => draw K v, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  intro v w x y hvw hxy hne Q ⟨h1, h2⟩
  have hne1 : ¬(v = x ∧ w = y) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  have hne2 : ¬(v = y ∧ w = x) := by rintro ⟨rfl, rfl⟩; exact hne (Set.pair_comm _ _)
  simp only [Fin.ext_iff] at hne1 hne2
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 hvw).2 with hvw | hvw <;>
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with hxy | hxy
  · exact key hvw hxy hne1 h1 h2
  · exact (key hvw hxy hne2 h1 (flip h2)).imp id Or.symm
  · exact (key hvw hxy (fun h => hne2 h.symm) (flip h1) h2).imp Or.symm id
  · exact (key hvw hxy (fun h => hne1 h.symm) (flip h1) (flip h2)).imp Or.symm Or.symm

end

/-! ### The Hamiltonian cycle -/

private theorem isEdge_succ {K : ℕ} {q u : ℕ → ℕ → Bool} {k : ℕ} (hk : k + 1 < 11 * (K * K)) :
    IsEdge K q u k (k + 1) := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hi : k / 11 / K < K := Nat.div_lt_of_lt_mul (by omega)
  have hp : k / 11 % K < K := Nat.mod_lt _ hK
  have hq : k / 11 / K * K + k / 11 % K = k / 11 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hs : k % 11 < 11 := Nat.mod_lt _ (by omega)
  have h1 : site K (k / 11 / K) (k / 11 % K) (k % 11) = k := by
    rw [site_eq (by omega), hq]; omega
  have h2 : site K (k / 11 / K) (k / 11 % K) (k % 11 + 1) = k + 1 := by
    rw [site_eq (by omega), hq]; omega
  have h := IsEdge.tile (q := q) (u := u) (k / 11 / K) (k / 11 % K) (k % 11, k % 11 + 1) hi hp ?_
  · rwa [h1, h2] at h
  · by_cases h10 : k % 11 = 10
    · have hn : k / 11 / K * K + k / 11 % K + 1 < K * K := by omega
      simp [cell, h10, hn]
    · exact cell_path _ _ _ _ _ _ (by omega)

private theorem isHamiltonian_of_succ {n : ℕ} (hn : 3 ≤ n) {es : List (ℕ × ℕ)}
    (h : ∀ k, k + 1 < n → (k, k + 1) ∈ es) (h0 : (0, n - 1) ∈ es) :
    (edgeGraph n es).IsHamiltonian := by
  refine (SimpleGraph.isHamiltonian_cycleGraph hn).mono ?_
  have key : ∀ v w : Fin n, (w - v).val = 1 → (edgeGraph n es).Adj v w := by
    intro v w hvw
    have h1 := Fin.coe_int_sub_eq_ite w v
    refine (SimpleGraph.fromRel_adj _ _ _).2 ?_
    split_ifs at h1 with h2
    · have h3 : w.val = v.val + 1 := by omega
      exact ⟨fun h => by rw [h] at h3; omega, Or.inl (h3 ▸ h v (by omega))⟩
    · have h3 : w.val = 0 := by omega
      have h4 : v.val = n - 1 := by omega
      exact ⟨fun h => by rw [h] at h4; omega, Or.inr (h3 ▸ h4 ▸ h0)⟩
  intro v w hvw
  rcases SimpleGraph.cycleGraph_adj'.1 hvw with h | h
  exacts [(key w v h).symm, key v w h]

/-! ### The columns -/

-- The column of the cell at position `p` of row `i`; also the position of the cell in column `p`.
private def col (K i p : ℕ) : ℕ := if i % 2 = 0 then p else K - 1 - p

section

variable {K i p : ℕ}

private theorem col_lt (hp : p < K) : col K i p < K := by
  unfold col; split_ifs <;> omega

private theorem col_col (hp : p < K) : col K i (col K i p) = p := by
  unfold col; split_ifs <;> omega

private theorem col_succ (hp : p < K) : col K (i + 1) (K - 1 - p) = col K i p := by
  unfold col; split_ifs <;> omega

private theorem col_inner (hp : 1 ≤ p) (hp' : p + 1 < K) : col K i p + 1 < K := by
  unfold col; split_ifs <;> omega

end

/-! ### Colorings -/

-- The colors of a cell whose row has color `x` and whose column has color `y`, when vertex `0` of
-- the next cell has color `z`. For different colors `a` and `b`, the third one is `-(a + b)`.
private def paint (x y z : Fin 3) (s : ℕ) : Fin 3 :=
  if x = y then
    let w := if z = x then x + 1 else z
    match s with
    | 1 | 3 | 6 | 9 => w
    | 2 | 4 | 7 | 10 => -(x + w)
    | 11 => z
    | _ => x
  else
    let w := -(x + y)
    match s with
    | 0 | 2 | 7 => x
    | 3 | 5 | 9 | 12 => y
    | 10 => if z = w then x else w
    | 11 => z
    | _ => w

set_option synthInstance.maxSize 1000 in
private theorem paint_valid : ∀ (x y z : Fin 3) (n r d q u : Bool), (r = false ∨ z = x) →
    (q = false ∨ x = y) → (u = false ∨ x ≠ y) →
      ∀ e ∈ cell n r d q u, paint x y z e.1 ≠ paint x y z e.2 := by decide +kernel

private theorem paint_ports : ∀ x y z, paint x y z 0 = x ∧ paint x y z 5 = y ∧
    paint x y z 11 = z ∧ paint x y z 12 = y ∧ paint x y z 10 ≠ z := by decide +kernel

set_option synthInstance.maxSize 1000 in
-- In a colored cell, `0` and `11` have the same color, and so do `5` and `12`. An edge `3-5` makes
-- the colors of `0` and `5` equal, and an edge `6-9` makes them different.
private theorem cross : ∀ c7 c8 : Fin 3, c7 ≠ c8 → ∀ c9, c8 ≠ c9 → c7 ≠ c9 → ∀ c2, c2 ≠ c8 →
    c2 ≠ c9 → ∀ c3, c3 ≠ c8 → c2 ≠ c3 → c3 ≠ c7 → ∀ c5, c5 ≠ c7 → ∀ c6, c5 ≠ c6 → c6 ≠ c7 →
    ∀ c4, c3 ≠ c4 → c4 ≠ c5 → ∀ c0, c0 ≠ c3 → c0 ≠ c4 → ∀ c1, c0 ≠ c1 → c1 ≠ c2 →
    ∀ c12, c1 ≠ c12 → c2 ≠ c12 → ∀ c10, c9 ≠ c10 → c10 ≠ c12 → ∀ c11, c10 ≠ c11 → c6 ≠ c11 →
    c9 ≠ c11 → c0 = c11 ∧ c5 = c12 ∧ (c3 ≠ c5 → c0 = c5) ∧ (c6 ≠ c9 → c0 ≠ c5) := by
  decide +kernel

section

variable {K : ℕ} {q u : ℕ → ℕ → Bool}

-- Colors `X` of the items that respect the extra edges extend to the grid.
private theorem exists_coloring (hK : 2 ≤ K) (X : ℕ → Fin 3)
    (hq : ∀ i p, i < K → p < K → q i p = true → X i = X (col K i p))
    (hu : ∀ i p, i < K → p < K → u i p = true → X i ≠ X (col K i p)) :
    ∃ c : ℕ → Fin 3, ∀ a b, IsEdge K q u a b → c a ≠ c b := by
  -- The color of vertex `0` of the next cell; after the last cell comes the first one.
  let Z : ℕ → ℕ → Fin 3 := fun i p =>
    if p + 1 < K then X i else X (if i + 1 < K then i + 1 else 0)
  let c : ℕ → Fin 3 := fun v => paint (X (v / 11 / K)) (X (col K (v / 11 / K) (v / 11 % K)))
    (Z (v / 11 / K) (v / 11 % K)) (v % 11)
  have hc : ∀ {i p s}, p < K → s < 11 →
      c (11 * (i * K + p) + s) = paint (X i) (X (col K i p)) (Z i p) s := by
    intro i p s hp hs
    obtain ⟨h1, h2, h3⟩ := div_site (i := i) hp hs
    simp only [c, h1, h2, h3]
  refine ⟨c, fun a b h => ?_⟩
  rcases h with - | ⟨i, p, e, hi, hp, he⟩
  · have h0 : c 0 = X 0 := by
      have := hc (i := 0) (p := 0) (s := 0) (by omega) (by omega)
      simpa [(paint_ports _ _ _).1] using this
    have hZ : Z (K - 1) (K - 1) = X 0 := by
      simp only [Z]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [site_last (by omega), hc (by omega) (by omega), h0, hZ]
    exact (paint_ports _ _ _).2.2.2.2.symm
  · have h1 := (full_lt e (cell_full _ _ _ _ _ e he)).1
    have h2 : c (site K i p e.2) = paint (X i) (X (col K i p)) (Z i p) e.2 := by
      rcases edge_cases hi hp he with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
      · rw [site_eq (by omega), hc hp h]
      · rw [h, site_right, hc h' (by omega), (paint_ports _ _ _).1, (paint_ports _ _ _).2.2.1]
        simp only [Z, h', ite_true]
      · rw [h, site, ite_eq_left rfl, hc (by omega) (by omega), col_succ hp,
          (paint_ports _ _ _).2.1, (paint_ports _ _ _).2.2.2.1]
      · rw [h, site_turn h', hc (by omega) (by omega), (paint_ports _ _ _).1,
          (paint_ports _ _ _).2.2.1]
        simp only [Z, h', lt_irrefl, ite_false, h'', ite_true]
    rw [site_eq (by omega), hc hp h1, h2]
    refine paint_valid _ _ _ _ _ _ _ _ ?_ ?_ ?_ e he
    · by_cases h : p + 1 < K <;> simp [Z, h]
    · cases h : q i p
      · exact Or.inl rfl
      · exact Or.inr (hq i p hi hp h)
    · cases h : u i p
      · exact Or.inl rfl
      · exact Or.inr (hu i p hi hp h)

-- `cross` in a cell with a next cell in its row and a cell below it.
private theorem cross_cell {c : ℕ → Fin 3} (hc : ∀ a b, IsEdge K q u a b → c a ≠ c b) {i p : ℕ}
    (hi : i + 1 < K) (hp : p + 1 < K) :
    c (site K i p 0) = c (site K i p 11) ∧ c (site K i p 5) = c (site K i p 12) ∧
      (q i p = true → c (site K i p 0) = c (site K i p 5)) ∧
      (u i p = true → c (site K i p 0) ≠ c (site K i p 5)) := by
  have hn : i * K + p + 1 < K * K := cell_bound (by omega : i < K) hp
  have h : ∀ e ∈ cell true true true (q i p) (u i p), c (site K i p e.1) ≠ c (site K i p e.2) :=
    fun e he => hc _ _ (.tile i p e (by omega) (by omega) (by simpa only [hn, hp, hi, decide_true]))
  have hb := fun e he => h e (cell_base _ _ e he)
  simp only [cell, ite_true, Bool.false_eq_true, ite_false, List.append_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at hb
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
    e21, e22, e23, e24⟩ := hb
  obtain ⟨h1, h2, h3, h4⟩ := cross _ _ e8 _ e9 e13 _ e11 e14 _ e12 e3 e15 _ e16 _ e6 e7 _ e4 e5 _
    e17 e18 _ e1 e2 _ e22 e23 _ e10 e24 _ e19 e20 e21
  exact ⟨h1, h2, fun hq => h3 (h (3, 5) (by simp [cell, hq])),
    fun hu => h4 (h (6, 9) (by simp [cell, hu]))⟩

-- A coloring of the grid gives colors `X` of the rows and `Y` of the columns.
private theorem exists_items {c : ℕ → Fin 3} (hc : ∀ a b, IsEdge K q u a b → c a ≠ c b) :
    ∃ X Y : ℕ → Fin 3, ∀ i j, i + 1 < K → 1 ≤ j → j + 1 < K →
      (q i (col K i j) = true → X i = Y j) ∧ (u i (col K i j) = true → X i ≠ Y j) := by
  have hX : ∀ i, i + 1 < K → ∀ p, p < K → c (site K i p 0) = c (site K i 0 0) := by
    intro i hi p
    induction p with
    | zero => exact fun _ => rfl
    | succ p ih =>
      intro hp
      rw [← ih (by omega), (cross_cell hc hi hp).1]
      rfl
  have hY : ∀ j, 1 ≤ j → j + 1 < K → ∀ i, i < K →
      c (site K i (col K i j) 5) = c (site K 0 (col K 0 j) 5) := by
    intro j hj1 hj2 i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega), (cross_cell hc hi (col_inner hj1 hj2)).2.1]
      congr 1
      have : K - 1 - col K i j = col K (i + 1) j := by unfold col; split_ifs <;> omega
      simp [site, this]
  refine ⟨fun i => c (site K i 0 0), fun j => c (site K 0 (col K 0 j) 5), fun i j hi hj1 hj2 => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := cross_cell hc hi (col_inner (i := i) hj1 hj2)
  rw [hX i hi _ (col_lt (by omega)), hY j hj1 hj2 i (by omega)] at h3 h4
  exact ⟨h3, h4⟩

end

/-! ### The edge list -/

-- The items: the ends of the edges in their order, between two dummies.
private def items (es : List (ℕ × ℕ)) : List ℕ := 0 :: (es.flatMap fun e => [e.1, e.2]) ++ [0]

-- The edges of a cell, then of a row, and then of the whole grid. A row is given by its item and
-- its number.
private def block (K i p : ℕ) (q u : Bool) : List (ℕ × ℕ) :=
  (cell (decide (i * K + p + 1 < K * K)) (decide (p + 1 < K)) (decide (i + 1 < K)) q u).map
    fun e => (site K i p e.1, site K i p e.2)

private def line (l : List ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  l.zipIdx.flatMap fun y => block l.length x.2 (col l.length x.2 y.2) (decide (x.1 = y.1))
    (decide (x.2 % 2 = 1) && decide (y.2 = x.2 + 1))

private def grid (l : List ℕ) : List (ℕ × ℕ) :=
  (0, 11 * (l.length * l.length) - 1) :: l.zipIdx.flatMap (line l)

-- The cells with an extra edge: those of a row and a column with the same item, and those of the
-- two ends of an edge of the given graph.
private def same (l : List ℕ) (i p : ℕ) : Bool :=
  decide (l.getD i 0 = l.getD (col l.length i p) 0)

private def ends (K i p : ℕ) : Bool := decide (i % 2 = 1) && decide (col K i p = i + 1)

section

variable {l : List ℕ}

private theorem mem_zipIdx_iff {a i : ℕ} : (a, i) ∈ l.zipIdx ↔ i < l.length ∧ a = l.getD i 0 := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by rw [List.getD_eq_getElem _ _ h]; exact h'.symm⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by rw [h', List.getD_eq_getElem _ _ h]⟩

private theorem mem_grid {e : ℕ × ℕ} :
    e ∈ grid l ↔ IsEdge l.length (same l) (ends l.length) e.1 e.2 := by
  constructor
  · intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact .last
    · obtain ⟨⟨a, i⟩, hx, h⟩ := List.mem_flatMap.1 h
      obtain ⟨⟨b, j⟩, hy, h⟩ := List.mem_flatMap.1 h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.1 hx
      obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.1 hy
      refine .tile i _ f hi (col_lt hj) ?_
      simpa only [same, ends, col_col hj] using hf
  · rintro h
    obtain ⟨a, b⟩ := e
    rcases h with - | ⟨i, p, f, hi, hp, hf⟩
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(l.getD i 0, i),
        mem_zipIdx_iff.2 ⟨hi, rfl⟩, List.mem_flatMap.2 ⟨(l.getD (col l.length i p) 0,
          col l.length i p), mem_zipIdx_iff.2 ⟨col_lt hp, rfl⟩, ?_⟩⟩)
      simp only [col_col hp]
      exact List.mem_map.2 ⟨f, hf, rfl⟩

private theorem block_nodup {K i p : ℕ} (hp : p < K) (q u : Bool) : (block K i p q u).Nodup := by
  have hinj : ∀ s s', s < 13 → s' < 13 → site K i p s = site K i p s' → s = s' := by
    intro s s' hs hs' h
    have h4 : (i + 1) * K = i * K + K := by ring
    simp only [site] at h
    split_ifs at h <;> omega
  refine (cell_nodup _ _ _ _ _).map_on fun e he f hf h => ?_
  obtain ⟨-, h1, h2⟩ := full_lt e (cell_full _ _ _ _ _ e he)
  obtain ⟨-, h3, h4⟩ := full_lt f (cell_full _ _ _ _ _ f hf)
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hinj _ _ (by omega) (by omega) h.1) (hinj _ _ h2 h4 h.2)

-- The smaller end of an edge of a cell determines the cell.
private theorem mem_block {K i p : ℕ} {q u : Bool} {e : ℕ × ℕ} (hp : p < K)
    (he : e ∈ block K i p q u) : e.1 / 11 / K = i ∧ e.1 / 11 % K = p := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, -, -⟩ := full_lt f (cell_full _ _ _ _ _ f hf)
  dsimp only
  rw [site_eq (by omega)]
  exact ⟨(div_site hp h1).1, (div_site hp h1).2.1⟩

-- A nested list whose parts recall their index has no repetitions if its parts have none.
private theorem nodup_flatMap_zipIdx {α β : Type} (l : List α) (f : α × ℕ → List β) (key : β → ℕ)
    (h1 : ∀ x ∈ l.zipIdx, (f x).Nodup) (h2 : ∀ x ∈ l.zipIdx, ∀ b ∈ f x, key b = x.2) :
    (l.zipIdx.flatMap f).Nodup := by
  have hd : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.nodup_flatMap.2 ⟨h1, (List.pairwise_map.1 hd).imp_of_mem ?_⟩
  intro x y hx hy hxy b hb hb'
  exact hxy ((h2 x hx b hb).symm.trans (h2 y hy b hb'))

private theorem grid_nodup (hl : 2 ≤ l.length) : (grid l).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨a, i⟩, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨⟨b, j⟩, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨f, hf, h⟩ := List.mem_map.1 h
    have hf := cell_full _ _ _ _ _ f hf
    obtain ⟨h1, h2, h3⟩ := full_lt f hf
    simp only [Prod.mk.injEq, site_eq (by omega : f.1 ≠ 12)] at h
    have h4 := full_zero f hf (by omega)
    rw [site_eq (by omega)] at h
    have : 2 * 2 ≤ l.length * l.length := Nat.mul_le_mul hl hl
    omega
  · refine nodup_flatMap_zipIdx l _ (fun e => e.1 / 11 / l.length) (fun x hx => ?_)
      fun x hx e he => ?_
    · refine nodup_flatMap_zipIdx l _ (fun e => col l.length x.2 (e.1 / 11 % l.length))
        (fun y hy => block_nodup (col_lt (mem_zipIdx_iff.1 hy).1) _ _) fun y hy e he => ?_
      have hy := (mem_zipIdx_iff.1 hy).1
      rw [(mem_block (col_lt hy) he).2, col_col hy]
    · obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
      exact (mem_block (col_lt (mem_zipIdx_iff.1 hy).1) he).1

end

private theorem items_length (es : List (ℕ × ℕ)) : (items es).length = 2 * es.length + 2 := by
  simp [items, List.length_flatMap, Nat.mul_comm]

private theorem items_getD (es : List (ℕ × ℕ)) {t : ℕ} (ht : t < es.length) :
    (items es).getD (2 * t + 1) 0 = es[t].1 ∧ (items es).getD (2 * t + 1 + 1) 0 = es[t].2 := by
  simp only [items, List.cons_append, List.getD_cons_succ]
  induction es generalizing t with
  | nil => simp at ht
  | cons e es ih =>
    cases t with
    | zero => simp
    | succ t => simpa [Nat.mul_add] using ih (by simpa using ht)

private theorem colorable_grid_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph (11 * ((items es).length * (items es).length)) (grid (items es))).Colorable 3 ↔
      (edgeGraph n es).Colorable 3 := by
  have hl := items_length es
  have hget := @items_getD es
  generalize items es = l at hl hget
  have hg : ∀ e ∈ grid l, e.1 < 11 * (l.length * l.length) ∧ e.2 < 11 * (l.length * l.length) ∧
      e.1 ≠ e.2 := fun e he => by
    have := (mem_grid.1 he).bounds (by omega)
    omega
  rw [colorable_iff_exists_colProper hg, colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨X, Y, hXY⟩ := exists_items (fun a b h => hc (a, b) (mem_grid.2 h))
    have hY : ∀ i j, i + 1 < l.length → 1 ≤ j → j + 1 < l.length → l.getD i 0 = l.getD j 0 →
        X i = Y j := fun i j hi hj1 hj2 h => (hXY i j hi hj1 hj2).1 (by
      simp only [same, col_col (by omega : j < l.length), h, decide_true])
    -- The color of a vertex is the color of any row that has it as its item.
    classical
    let f : ℕ → Fin 3 := fun v =>
      if h : ∃ i, i + 1 < l.length ∧ l.getD i 0 = v then X h.choose else 0
    have hf : ∀ i, 1 ≤ i → i + 1 < l.length → f (l.getD i 0) = X i := by
      intro i hi1 hi2
      have h : ∃ j, j + 1 < l.length ∧ l.getD j 0 = l.getD i 0 := ⟨i, hi2, rfl⟩
      simp only [f, h, dite_true]
      rw [hY _ i h.choose_spec.1 hi1 hi2 h.choose_spec.2, hY i i hi2 hi1 hi2 rfl]
    refine ⟨f, fun e he => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    obtain ⟨h1, h2⟩ := hget ht
    rw [← h1, ← h2, hf (2 * t + 1) (by omega) (by omega), hf (2 * t + 1 + 1) (by omega) (by omega),
      hY (2 * t + 1 + 1) _ (by omega) (by omega) (by omega) rfl]
    refine (hXY (2 * t + 1) (2 * t + 1 + 1) (by omega) (by omega) (by omega)).2 ?_
    simp only [ends, col_col (by omega : 2 * t + 1 + 1 < l.length), decide_true, Bool.and_true,
      decide_eq_true_eq]
    omega
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := exists_coloring (K := l.length) (q := same l) (u := ends l.length) (by omega)
      (fun i => f (l.getD i 0))
      (fun i p _ _ h => by
        simp only [same, decide_eq_true_eq] at h
        simp only [h])
      (fun i p hi hp h => by
        simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨h1, h2⟩ := h
        have h3 := col_lt (i := i) hp
        obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t + 1 := ⟨i / 2, by omega⟩
        obtain ⟨h4, h5⟩ := hget (by omega : t < es.length)
        simp only [h2, h4, h5]
        exact hf _ (List.getElem_mem _))
    exact ⟨c, fun e he => hc _ _ (mem_grid.1 he)⟩

/-! ### The output instance -/

private def output (i : GraphColoringInstance) : GraphColoringInstance :=
  (11 * ((items i.2.1).length * (items i.2.1).length), grid (items i.2.1), 3)

private theorem output_wellFormed (i : GraphColoringInstance) : WellFormed (output i) := by
  have hl := items_length i.2.1
  have hb : ∀ e ∈ grid (items i.2.1), e.1 < e.2 ∧
      e.2 < 11 * ((items i.2.1).length * (items i.2.1).length) :=
    fun e he => (mem_grid.1 he).bounds (by omega)
  have hN : 3 ≤ 11 * ((items i.2.1).length * (items i.2.1).length) := by
    have : 2 * 2 ≤ (items i.2.1).length * (items i.2.1).length :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨⟨grid_nodup (by omega), fun e he => ?_⟩, rfl,
    isPlanar_of_isEdge (by omega) (by omega) (fun e he => mem_grid.1 he) _, hN,
    isHamiltonian_of_succ hN (fun k hk => mem_grid.2 (isEdge_succ hk)) (mem_grid.2 .last)⟩
  have h := hb e he
  exact ⟨h.1.trans h.2, h.2, h.1.ne, fun h' => absurd (hb _ h').1 h.1.asymm⟩

section PolynomialTime

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α : Type} [BitstringEncoding α]

private theorem poly_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

private theorem poly_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp .natEq

private theorem poly_mod {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) : PolyRaw fun a => f a % n :=
  (hf.pair (.const n)).comp BinaryNatArith.natMod_raw

private theorem poly_col {K i p : α → ℕ} (hK : PolyRaw K) (hi : PolyRaw i) (hp : PolyRaw p) :
    PolyRaw fun a => col (K a) (i a) (p a) :=
  (PolyRaw.ite (poly_eq (poly_mod hi 2) (.const 0)) hp
    (.natSub (.natSub hK (.const 1)) hp)).congr fun a => by simp only [col, decide_eq_true_eq]

private theorem poly_site {K i p s : α → ℕ} (hK : PolyRaw K) (hi : PolyRaw i) (hp : PolyRaw p)
    (hs : PolyRaw s) : PolyRaw fun a => site (K a) (i a) (p a) (s a) :=
  (PolyRaw.ite (poly_eq hs (.const 12))
    (.natAdd (.natMul (.const 11) (.natAdd (.natMul (.natAdd hi (.const 1)) hK)
      (.natSub (.natSub hK (.const 1)) hp))) (.const 5))
    (.natAdd (.natMul (.const 11) (.natAdd (.natMul hi hK) hp)) hs)).congr fun a => by
      simp only [site, decide_eq_true_eq]

private theorem poly_block {K i p : α → ℕ} {q u : α → Bool} (hK : PolyRaw K) (hi : PolyRaw i)
    (hp : PolyRaw p) (hq : PolyRaw q) (hu : PolyRaw u) :
    PolyRaw fun a => block (K a) (i a) (p a) (q a) (u a) := by
  have opt : ∀ (l : List (ℕ × ℕ)) {b : α → Bool}, PolyRaw b →
      PolyRaw fun a => if b a then l else [] := fun l _ hb => PolyRaw.ite hb (.const l) (.const [])
  have hcell : PolyRaw fun a => cell (decide (i a * K a + p a + 1 < K a * K a))
      (decide (p a + 1 < K a)) (decide (i a + 1 < K a)) (q a) (u a) :=
    ((((PolyRaw.append (.const _) (opt _ (poly_lt (.natAdd (.natAdd (.natMul hi hK) hp) (.const 1))
      (.natMul hK hK)))).append (opt _ (poly_lt (.natAdd hp (.const 1)) hK))).append
        (opt _ (poly_lt (.natAdd hi (.const 1)) hK))).append (opt _ hq)).append (opt _ hu)
  have hsite : ∀ {s : α × (ℕ × ℕ) → ℕ}, PolyRaw s →
      PolyRaw fun z : α × (ℕ × ℕ) => site (K z.1) (i z.1) (p z.1) (s z) :=
    poly_site (PolyRaw.fst.comp hK) (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hp)
  exact PolyRaw.listMap
    (f := fun a (e : ℕ × ℕ) => (site (K a) (i a) (p a) e.1, site (K a) (i a) (p a) e.2)) hcell
    ((hsite (PolyRaw.snd.comp .fst)).pair (hsite (PolyRaw.snd.comp .snd)))

private theorem poly_grid : PolyRaw grid := by
  have hK : PolyRaw fun w : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => w.1.1.length :=
    (PolyRaw.fst.comp .fst).comp .length
  have ha : PolyRaw fun w : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => w.1.2.1 :=
    (PolyRaw.fst.comp .snd).comp .fst
  have hi : PolyRaw fun w : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => w.1.2.2 :=
    (PolyRaw.fst.comp .snd).comp .snd
  have hb : PolyRaw fun w : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => w.2.1 := PolyRaw.snd.comp .fst
  have hj : PolyRaw fun w : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => w.2.2 := PolyRaw.snd.comp .snd
  have hline : PolyRaw fun z : List ℕ × (ℕ × ℕ) => line z.1 z.2 :=
    PolyRaw.listFlatMapIdx (h := fun z : List ℕ × (ℕ × ℕ) => z.1)
      (f := fun z y => block z.1.length z.2.2 (col z.1.length z.2.2 y.2)
        (decide (z.2.1 = y.1)) (decide (z.2.2 % 2 = 1) && decide (y.2 = z.2.2 + 1))) .fst
      (poly_block hK hi (poly_col hK hi hj) (poly_eq ha hb) (PolyRaw.boolOp (· && ·)
        (poly_eq (poly_mod hi 2) (.const 1)) (poly_eq hj (.natAdd hi (.const 1)))))
  have hfirst : PolyRaw fun l : List ℕ => (0, 11 * (l.length * l.length) - 1) :=
    (PolyRaw.const 0).pair (.natSub (.natMul (.const 11) (.natMul .length .length)) (.const 1))
  exact hfirst.cons (PolyRaw.listFlatMapIdx (h := fun l : List ℕ => l) .id hline)

private theorem poly_output : PolyRaw output := by
  have hitems : PolyRaw fun i : GraphColoringInstance => items i.2.1 :=
    PolyRaw.append (PolyRaw.cons (.const 0) (PolyRaw.listFlatMap
      (h := fun i : GraphColoringInstance => i.2.1) (f := fun _ e => [e.1, e.2])
      (PolyRaw.snd.comp .fst) (PolyRaw.cons (PolyRaw.snd.comp .fst)
        (PolyRaw.singleton (PolyRaw.snd.comp .snd))))) (.const [0])
  have hlen := hitems.comp .length
  exact PolyRaw.pair (.natMul (.const 11) (.natMul hlen hlen))
    ((hitems.comp poly_grid).pair (.const 3))

end PolynomialTime

/-! ### The reduction -/

/-- **SAT reduces to 3-COLORABILITY on planar Hamiltonian graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cavallaro (2019), Theorem 4.5; Dailey (1980); Garey and
Johnson (1979), [GT4] (parent problem). -/
public theorem satDec_polyManyOneRed_threeColorabilityPlanarHamiltonian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityPlanarHamiltonianDec := by
  obtain ⟨F, hF, hFe⟩ := poly_output
  refine ⟨F ∘ (GraphColoring.Transducer.convF ∘ Cslib.Complexity.Karp.reduceCol),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      GraphColoring.Transducer.isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hw := GraphColoring.Hardness.wellFormed_target fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply,
    hx, GraphColoring.Hardness.convF_encodeE, hFe,
    ← GraphColoring.Hardness.graphColoringDec_target hb]
  apply Bool.eq_iff_iff.mpr
  simp only [threeColorabilityPlanarHamiltonianDec, GraphColoring.graphColoringDec,
    BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq, output_wellFormed, hw, true_and]
  exact (colorable_grid_iff fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian
