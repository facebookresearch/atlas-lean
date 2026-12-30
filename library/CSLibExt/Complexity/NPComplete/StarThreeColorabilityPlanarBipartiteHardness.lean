/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS

`satDec_polyManyOneRed_starThreeColorabilityPlanarBipartite` goes through 3-COLOR. From a graph
with `n` vertices and `m` edges it builds a planar grid with a column for each vertex and a row for
each edge.

* **Tiles.** The tiles of the grid are copies of one planar graph with 13 vertices, a crossover: in
  a proper 3-coloring its opposite corners get equal colors, while two neighboring corners can get
  equal or different colors. Neighboring tiles share a corner, so a proper 3-coloring of the grid
  gives a color to each column and to each row. One more edge forces the column and the row of a
  tile to have equal colors, and another one forces them to have different colors. The row of the
  edge `uv` uses the first in column `u` and the second in column `v`, so the grid is 3-colorable
  exactly when the graph is.
* **Star colorings.** Each edge of the grid is replaced by a copy of `K_{2,3}` with the ends of the
  edge as its part of size 2. In a star 3-coloring the two ends then get different colors, and
  conversely the three new vertices can take the third color.
* **Planarity.** `SimpleGraph.IsPlanar` asks for a straight-line drawing. A tile is drawn with
  integer coordinates in a square of side 52. The kernel checks its segments two by two
  (`arcs_clear`), and different tiles meet only in shared corners.
* **Running time.** Two nested loops with unary counters write the grid from the encoding of the
  graph as a binary CSP (`Cslib.Complexity.Karp.reduceCsp`).

The use of `K_{2,3}` is the one that
`CSLibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartiteDefs` records from the source,
which starts from PLANAR 3-COLORABILITY. Here the planar graph is built together with its drawing
instead. The tile, its drawing and the grid are derived here; a computer search found the tile and
the drawing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite

open SimpleGraph Computability BitstringEncoding ComplexityTheory
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (ori' segment_comm segment_sep segment_share)

/-! ### The tile -/

/-- A vertex near a tile: `(a, b, k)` is vertex `k` of the tile `a` rows down and `b` columns to the
right. The corners of a tile are its vertices `0` (top) and `1` (left), the vertex `1` of the tile
on the right and the vertex `0` of the tile below. -/
private abbrev Loc := ℕ × ℕ × ℕ

/-- The edges of a tile before the replacement by `K_{2,3}`, called joins. The first four lines are
alike: line `i` has the hub `2`, the rim vertices `3 + i` and `3 + (i + 1) % 4`, the outer vertex
`7 + i` and two consecutive corners. The last two joins are used only in some tiles. -/
private def join : Fin 26 → Loc × Loc :=
  let v (k : ℕ) : Loc := (0, 0, k)
  let top := v 0
  let right : Loc := (0, 1, 1)
  let bottom : Loc := (1, 0, 0)
  let left := v 1
  ![(v 2, v 3), (v 3, v 4), (v 3, v 7), (top, v 3), (top, v 7), (right, v 7),
    (v 2, v 4), (v 4, v 5), (v 4, v 8), (right, v 4), (right, v 8), (bottom, v 8),
    (v 2, v 5), (v 5, v 6), (v 5, v 9), (bottom, v 5), (bottom, v 9), (left, v 9),
    (v 2, v 6), (v 6, v 3), (v 6, v 10), (left, v 6), (left, v 10), (top, v 10),
    (v 5, left), (v 3, v 10)]

/-- An edge of a tile after the replacement: `(i, c, s)` goes from an end of join `i`, the first
end when `s` is true, to the middle vertex `c` of the copy of `K_{2,3}` for join `i`. -/
private abbrev Arc := Fin 26 × Fin 3 × Bool

/-- The 156 arcs of a tile with all its joins. -/
private def allArcs : List Arc := List.finRange 26 ×ˢ (List.finRange 3 ×ˢ [true, false])

/-- The end of the join of an arc. -/
private def foot (a : Arc) : Loc := if a.2.2 then (join a.1).1 else (join a.1).2

/-- The number in its tile of the middle vertex of an arc. -/
private def head (a : Arc) : ℕ := 11 + 3 * a.1.val + a.2.1.val

private theorem mem_allArcs (a : Arc) : a ∈ allArcs := by
  obtain ⟨i, c, s⟩ := a
  cases s <;> simp [allArcs]

private theorem foot_cases (a : Arc) : (foot a).2.2 < 11 ∧
    (foot a = (0, 0, (foot a).2.2) ∨ foot a = (0, 1, 1) ∨ foot a = (1, 0, 0)) := by
  revert a
  decide +kernel

private theorem head_lt (a : Arc) : 11 ≤ head a ∧ head a < 89 := by
  unfold head
  omega

private theorem arc_ext {a b : Arc} (h : head a = head b) (hf : foot a = foot b) : a = b := by
  obtain ⟨i, c, s⟩ := a
  obtain ⟨j, d, t⟩ := b
  simp only [head] at h
  obtain rfl : i = j := Fin.ext (by omega)
  obtain rfl : c = d := Fin.ext (by omega)
  have : ∀ i, (join i).1 ≠ (join i).2 := by decide
  cases s <;> cases t <;> simp_all [foot, eq_comm]

/-! ### The grid -/

/-- The number of vertex `k` of the tile in row `r` and column `j` of a grid with `w` columns. -/
private def vtx (w r j k : ℕ) : ℕ := 89 * (w * r + j) + k

/-- The number of a vertex near the tile in row `r` and column `j`. -/
private def place (w r j : ℕ) (p : Loc) : ℕ := vtx w (r + p.1) (j + p.2.1) p.2.2

/-- The edge that is the copy of the arc `a` in the tile in row `r` and column `j`. -/
private def link (w r j : ℕ) (a : Arc) : ℕ × ℕ := (place w r j (foot a), vtx w r j (head a))

/-- The number of the extra join in column `j` of the row of the edge `e`: join 24 makes the two
colors of a tile equal, and join 25 makes them different. The value 0 stands for no extra join. -/
private def extra (e : ℕ × ℕ) (j : ℕ) : ℕ := if j = e.1 then 24 else if j = e.2 then 25 else 0

/-- The arcs of a tile with the extra join `t`. -/
private def arcs (t : ℕ) : List Arc := allArcs.filter fun a => a.1.val < 24 ∨ a.1.val = t

/-- The edges of the grid of a graph with `n` vertices and the edges `e 0, …, e (m - 1)`. -/
private def links (n m : ℕ) (e : ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range m).sigma fun r => (List.range n).sigma fun j => arcs (extra (e r) j)).map
    fun x => link (n + 1) x.1 x.2.1 x.2.2

/-- The instance of a graph. Its last row and its last column only hold corners. -/
private def grid (n m : ℕ) (e : ℕ → ℕ × ℕ) : StarThreeColorabilityPlanarBipartiteInstance :=
  (89 * ((n + 1) * (m + 1)), links n m e)

variable {n m r j : ℕ} {e : ℕ → ℕ × ℕ}

private theorem mem_arcs {t : ℕ} {a : Arc} : a ∈ arcs t ↔ a.1.val < 24 ∨ a.1.val = t := by
  simp [arcs, mem_allArcs]

private theorem mem_links {x : ℕ × ℕ} : x ∈ links n m e ↔
    ∃ r < m, ∃ j < n, ∃ a ∈ arcs (extra (e r) j), link (n + 1) r j a = x := by
  simp only [links, List.mem_map, Sigma.exists, List.mem_sigma, List.mem_range, and_assoc,
    exists_and_left]

private theorem vtx_spec {w k : ℕ} (hj : j < w) (hk : k < 89) :
    vtx w r j k / 89 / w = r ∧ vtx w r j k / 89 % w = j ∧ vtx w r j k % 89 = k := by
  have h : vtx w r j k / 89 = w * r + j := by
    unfold vtx
    omega
  rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold vtx
  omega

private theorem head_spec (hj : j < n) (a : Arc) :
    (link (n + 1) r j a).2 / 89 / (n + 1) = r ∧ (link (n + 1) r j a).2 / 89 % (n + 1) = j ∧
      (link (n + 1) r j a).2 % 89 = head a :=
  vtx_spec (by omega) (head_lt a).2

private theorem foot_spec (hj : j < n) (a : Arc) :
    (link (n + 1) r j a).1 / 89 / (n + 1) = r + (foot a).1 ∧
      (link (n + 1) r j a).1 / 89 % (n + 1) = j + (foot a).2.1 ∧
      (link (n + 1) r j a).1 % 89 = (foot a).2.2 := by
  obtain ⟨hk, h⟩ := foot_cases a
  refine vtx_spec ?_ (by omega)
  rcases h with h | h | h <;> rw [h] <;> dsimp only <;> omega

private theorem link_inj {r' j' : ℕ} {a a' : Arc} (hj : j < n) (hj' : j' < n)
    (h : link (n + 1) r j a = link (n + 1) r' j' a') : r = r' ∧ j = j' ∧ a = a' := by
  obtain ⟨h₁, h₂, h₃⟩ := head_spec (r := r) hj a
  obtain ⟨h₁', h₂', h₃'⟩ := head_spec (r := r') hj' a'
  obtain ⟨g₁, g₂, g₃⟩ := foot_spec (r := r) hj a
  obtain ⟨g₁', g₂', g₃'⟩ := foot_spec (r := r') hj' a'
  rw [h] at h₁ h₂ h₃ g₁ g₂ g₃
  refine ⟨by omega, by omega, arc_ext (by omega) (Prod.ext ?_ (Prod.ext ?_ ?_))⟩ <;> omega

/-- The ends of joins come first and the middle vertices come second in every edge of the grid. -/
private theorem links_mod {x : ℕ × ℕ} (h : x ∈ links n m e) : x.1 % 89 < 11 ∧ 11 ≤ x.2 % 89 := by
  obtain ⟨r, -, j, hj, a, -, rfl⟩ := mem_links.mp h
  rw [(foot_spec hj a).2.2, (head_spec hj a).2.2]
  exact ⟨(foot_cases a).1, (head_lt a).1⟩

private theorem links_lt {x : ℕ × ℕ} (h : x ∈ links n m e) :
    x.1 < (grid n m e).1 ∧ x.2 < (grid n m e).1 := by
  obtain ⟨r, hr, j, hj, a, -, rfl⟩ := mem_links.mp h
  have lt {r j k : ℕ} (hr : r ≤ m) (hj : j < n + 1) (hk : k < 89) :
      vtx (n + 1) r j k < 89 * ((n + 1) * (m + 1)) := by
    have := Nat.mul_le_mul_left (n + 1) hr
    rw [Nat.mul_add (n + 1) m 1]
    unfold vtx
    omega
  obtain ⟨hk, h⟩ := foot_cases a
  refine ⟨lt ?_ ?_ (by omega), lt hr.le (by omega) (head_lt a).2⟩ <;>
    rcases h with h | h | h <;> rw [h] <;> dsimp only <;> omega

private theorem nodup_links : (links n m e).Nodup := by
  have ha (t : ℕ) : (arcs t).Nodup :=
    ((List.nodup_finRange 26).product ((List.nodup_finRange 3).product (by decide))).filter _
  refine (List.nodup_range.sigma fun r => List.nodup_range.sigma fun j => ha _).map_on ?_
  rintro ⟨r, j, a⟩ h ⟨r', j', a'⟩ h' he
  simp only [List.mem_sigma, List.mem_range] at h h'
  obtain ⟨rfl, rfl, rfl⟩ := link_inj h.2.1 h'.2.1 he
  rfl

private theorem adj_iff (x y : Fin (grid n m e).1) : (Graph (grid n m e)).Adj x y ↔
    (x.val, y.val) ∈ links n m e ∨ (y.val, x.val) ∈ links n m e := by
  refine (fromRel_adj _ x y).trans (and_iff_right_of_imp ?_)
  rintro h rfl
  exact h.elim (fun h => (links_mod h).1.not_ge (links_mod h).2)
    fun h => (links_mod h).1.not_ge (links_mod h).2

private theorem bipartite : (Graph (grid n m e)).IsBipartite := by
  refine ⟨Coloring.mk (fun x => if x.val % 89 < 11 then 0 else 1) fun {x y} h => ?_⟩
  rcases (adj_iff x y).mp h with h | h <;> simp [(links_mod h).1, (links_mod h).2.not_gt]

/-! ### Drawing the grid -/

/-- The points of the first 11 vertices of a tile. The square of the tile has side 52, and the
second coordinate grows downwards. -/
private def base : ℕ → ℕ × ℕ
  | 0 => (26, 0) | 1 => (0, 26) | 2 => (26, 26)
  | 3 => (34, 16) | 4 => (36, 34) | 5 => (18, 36) | 6 => (16, 18)
  | 7 => (42, 8) | 8 => (44, 42) | 9 => (10, 44) | _ => (8, 10)

/-- The point of one of the first 11 vertices of a tile or of a neighboring tile. -/
private def near (p : Loc) : ℕ × ℕ := (52 * p.2.1 + (base p.2.2).1, 52 * p.1 + (base p.2.2).2)

/-- The point of vertex `k` of a tile. The three middle vertices of a join lie side by side, just to
the right of its midpoint. -/
private def spot (k : ℕ) : ℕ × ℕ :=
  if k < 11 then base k
  else
    let p := join (Fin.ofNat 26 ((k - 11) / 3))
    (((near p.1).1 + (near p.2).1) / 2 + (k - 11) % 3 + 1, ((near p.1).2 + (near p.2).2) / 2)

/-- The orientation test `0 < ori' a b c` on points with coordinates in `ℕ`. -/
private def turn (a b c : ℕ × ℕ) : Bool :=
  Nat.blt (a.2 * b.1 + b.2 * c.1 + c.2 * a.1) (a.1 * b.2 + b.1 * c.2 + c.1 * a.2)

/-- One of the segments `ab` and `cd` lies strictly on one side of the line of the other, or they
share their first or their second endpoint and are not collinear. -/
private def clear (a b c d : ℕ × ℕ) : Bool :=
  (turn a b c && turn a b d) || (turn b a c && turn b a d) ||
  (turn c d a && turn c d b) || (turn d c a && turn d c b) ||
  (decide (a = c) && (turn a b d || turn a d b)) ||
  (decide (b = d) && (turn b a c || turn b c a))

private theorem arcs_clear : allArcs.Pairwise fun a b =>
    clear (near (foot a)) (spot (head a)) (near (foot b)) (spot (head b)) := by
  decide +kernel

private theorem foot_near (a : Arc) : (near (foot a)).1 ≤ 52 ∧ (near (foot a)).2 ≤ 52 := by
  revert a
  decide +kernel

private theorem head_inside (a : Arc) : (0 < (spot (head a)).1 ∧ (spot (head a)).1 < 52) ∧
    0 < (spot (head a)).2 ∧ (spot (head a)).2 < 52 := by
  revert a
  decide +kernel

private theorem spot_lt : ∀ k : Fin 89, (spot k).1 < 52 ∧ (spot k).2 < 52 := by decide +kernel

private theorem spot_inj : ∀ k l : Fin 89, spot k = spot l → k = l := by decide +kernel

/-- The condition of `SimpleGraph.IsPlanar` on two segments. -/
private def Meet (a b c d : ℝ × ℝ) : Prop := Segment a b ∩ Segment c d ⊆ {a, b} ∩ {c, d}

section Meet

variable {a b c d : ℝ × ℝ}

private theorem Meet.symm (h : Meet a b c d) : Meet c d a b := by
  unfold Meet
  rwa [Set.inter_comm, Set.inter_comm {c, d}]

private theorem Meet.flip (h : Meet a b c d) : Meet b a c d := by
  unfold Meet
  rwa [segment_comm b, Set.pair_comm b]

private theorem Meet.of_side (hc : 0 < ori' a b c) (hd : 0 < ori' a b d) : Meet a b c d :=
  (segment_sep a b c d (mul_pos hc hd)).trans (Set.empty_subset _)

private theorem Meet.of_share (h : 0 < ori' a b c) : Meet a b a c :=
  (segment_share a b c h.ne').trans (by simp)

end Meet

/-- The point of `p` in the tile in row `r` and column `j`. -/
private def pt (r j : ℕ) (p : ℕ × ℕ) : ℝ × ℝ := ((52 * j + p.1 : ℕ), (52 * r + p.2 : ℕ))

private theorem meet_of_clear {a b c d : ℕ × ℕ} (h : clear a b c d = true) :
    Meet (pt r j a) (pt r j b) (pt r j c) (pt r j d) := by
  have ht {a b c : ℕ × ℕ} (h : turn a b c = true) : 0 < ori' (pt r j a) (pt r j b) (pt r j c) := by
    have h' : (a.2 * b.1 + b.2 * c.1 + c.2 * a.1 : ℝ) < a.1 * b.2 + b.1 * c.2 + c.1 * a.2 := by
      exact_mod_cast Nat.blt_eq.mp h
    simp only [ori', pt]
    push_cast
    linarith
  simp only [clear, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | h) | ⟨rfl, h | h⟩) | ⟨rfl, h | h⟩
  · exact .of_side (ht h.1) (ht h.2)
  · exact (Meet.of_side (ht h.1) (ht h.2)).flip
  · exact (Meet.of_side (ht h.1) (ht h.2)).symm
  · exact (Meet.of_side (ht h.1) (ht h.2)).flip.symm
  · exact .of_share (ht h)
  · exact (Meet.of_share (ht h)).symm
  · exact (Meet.of_share (ht h)).flip.symm.flip.symm
  · exact (Meet.of_share (ht h)).flip.symm.flip

private abbrev footPt (r j : ℕ) (a : Arc) : ℝ × ℝ := pt r j (near (foot a))
private abbrev headPt (r j : ℕ) (a : Arc) : ℝ × ℝ := pt r j (spot (head a))

/-- An arc stays in the square of its tile, and only its foot can lie on the boundary. -/
private theorem in_square {a : Arc} {p : ℝ × ℝ} (hp : p ∈ Segment (footPt r j a) (headPt r j a)) :
    ((52 * j ≤ p.1 ∧ p.1 ≤ 52 * (j + 1)) ∧ 52 * r ≤ p.2 ∧ p.2 ≤ 52 * (r + 1)) ∧
      (p = footPt r j a ∨
        (52 * j < p.1 ∧ p.1 < 52 * (j + 1)) ∧ 52 * r < p.2 ∧ p.2 < 52 * (r + 1)) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hp
  have key {k x y : ℕ} {u : ℝ}
      (hu : u = (52 * k + x : ℕ) + t * ((52 * k + y : ℕ) - (52 * k + x : ℕ)))
      (hx : x ≤ 52) (hy : 0 < y ∧ y < 52) :
      (52 * k ≤ u ∧ u ≤ 52 * (k + 1)) ∧ (0 < t → 52 * k < u ∧ u < 52 * (k + 1)) := by
    have hx : (x : ℝ) ≤ 52 := by exact_mod_cast hx
    have hy₀ : (0 : ℝ) < y := by exact_mod_cast hy.1
    have hy₁ : (y : ℝ) < 52 := by exact_mod_cast hy.2
    have hu : u = 52 * k + ((1 - t) * x + t * y) := by
      rw [hu]
      push_cast
      ring
    have h₂ := mul_nonneg (sub_nonneg.mpr h₁) x.cast_nonneg
    have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx)
    refine ⟨⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · linarith [mul_nonneg h₀ hy₀.le]
    · linarith [mul_nonneg h₀ (sub_pos.mpr hy₁).le]
    · linarith [mul_pos h hy₀]
    · linarith [mul_pos h (sub_pos.mpr hy₁)]
  have hx' := key hx (foot_near a).1 (head_inside a).1
  have hy' := key hy (foot_near a).2 (head_inside a).2
  refine ⟨⟨hx'.1, hy'.1⟩, ?_⟩
  rcases h₀.eq_or_lt with rfl | h
  · exact .inl (Prod.ext (by simpa using hx) (by simpa using hy))
  · exact .inr ⟨hx'.2 h, hy'.2 h⟩

private theorem meet_arcs {r' j' : ℕ} {a a' : Arc} (h : ¬(r = r' ∧ j = j' ∧ a = a')) :
    Meet (footPt r j a) (headPt r j a) (footPt r' j' a') (headPt r' j' a') := by
  by_cases ht : r = r' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := ht
    have : Std.Symm fun a b => Meet (footPt r j a) (headPt r j a) (footPt r j b) (headPt r j b) :=
      ⟨fun _ _ => Meet.symm⟩
    exact (arcs_clear.imp meet_of_clear).forall (mem_allArcs a) (mem_allArcs a')
      fun he => h ⟨rfl, rfl, he⟩
  rintro p ⟨hp, hp'⟩
  -- A square and the interior of another one are disjoint.
  have far {r j r' j' : ℕ} (hn : ¬(r = r' ∧ j = j'))
      (hc : (52 * j ≤ p.1 ∧ p.1 ≤ 52 * (j + 1)) ∧ 52 * r ≤ p.2 ∧ p.2 ≤ 52 * (r + 1))
      (ho : (52 * j' < p.1 ∧ p.1 < 52 * (j' + 1)) ∧ 52 * r' < p.2 ∧ p.2 < 52 * (r' + 1)) :
      False := by
    have h₁ : (j : ℝ) < j' + 1 := by linarith
    have h₂ : (j' : ℝ) < j + 1 := by linarith
    have h₃ : (r : ℝ) < r' + 1 := by linarith
    have h₄ : (r' : ℝ) < r + 1 := by linarith
    norm_cast at h₁ h₂ h₃ h₄
    omega
  obtain ⟨hc, ho⟩ := in_square hp
  obtain ⟨hc', ho'⟩ := in_square hp'
  exact ⟨.inl (ho.resolve_right (far (fun h => ht ⟨h.1.symm, h.2.symm⟩) hc')),
    .inl (ho'.resolve_right (far ht hc))⟩

/-- The point of vertex number `x` of a grid with `w` columns. -/
private def pos (w x : ℕ) : ℝ × ℝ := pt (x / 89 / w) (x / 89 % w) (spot (x % 89))

private theorem pos_foot (hj : j < n) (a : Arc) :
    pos (n + 1) (link (n + 1) r j a).1 = footPt r j a := by
  obtain ⟨h₁, h₂, h₃⟩ := foot_spec (r := r) hj a
  simp only [pos, h₁, h₂, h₃, spot, ite_eq_left (foot_cases a).1, pt, near]
  congr 2 <;> ring

private theorem pos_head (hj : j < n) (a : Arc) :
    pos (n + 1) (link (n + 1) r j a).2 = headPt r j a := by
  obtain ⟨h₁, h₂, h₃⟩ := head_spec (r := r) hj a
  simp only [pos, h₁, h₂, h₃]

private theorem pos_inj {w x y : ℕ} (h : pos w x = pos w y) : x = y := by
  have lt (x : ℕ) : x % 89 < 89 := Nat.mod_lt _ (by decide)
  have hb (x : ℕ) : (spot (x % 89)).1 < 52 ∧ (spot (x % 89)).2 < 52 := spot_lt ⟨_, lt x⟩
  have hx := hb x
  have hy := hb y
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h₁ := Nat.cast_injective h₁
  have h₂ := Nat.cast_injective h₂
  have hk : x % 89 = y % 89 := congrArg Fin.val (spot_inj ⟨_, lt x⟩ ⟨_, lt y⟩
    (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  have hr : x / 89 / w = y / 89 / w := by omega
  have hj : x / 89 % w = y / 89 % w := by omega
  have hq : x / 89 = y / 89 := by
    rw [← Nat.div_add_mod (x / 89) w, ← Nat.div_add_mod (y / 89) w, hr, hj]
  omega

private theorem planar : (Graph (grid n m e)).IsPlanar := by
  have hinj : Function.Injective fun x : Fin (grid n m e).1 => pos (n + 1) x.val :=
    fun x y h => Fin.ext (pos_inj h)
  have key {x y : Fin (grid n m e).1} (h : (Graph (grid n m e)).Adj x y) : ∃ r j a, j < n ∧
      (link (n + 1) r j a = (x.val, y.val) ∨ link (n + 1) r j a = (y.val, x.val)) := by
    rcases (adj_iff x y).mp h with h | h <;> obtain ⟨r, -, j, hj, a, -, h⟩ := mem_links.mp h
    exacts [⟨r, j, a, hj, .inl h⟩, ⟨r, j, a, hj, .inr h⟩]
  refine .inr ⟨_, hinj, fun x y h => hinj.ne h.ne, fun x y x' y' h h' hne => ?_⟩
  obtain ⟨r, j, a, hj, hl⟩ := key h
  obtain ⟨r', j', a', hj', hl'⟩ := key h'
  have hm := meet_arcs (r := r) (j := j) (a := a) (r' := r') (j' := j') (a' := a') (by
    rintro ⟨rfl, rfl, rfl⟩
    refine hne ?_
    rcases hl with hl | hl <;> rw [hl] at hl' <;>
      simp only [Prod.mk.injEq, Fin.val_inj] at hl' <;>
      rcases hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Set.pair_comm])
  rw [← pos_foot hj, ← pos_head hj, ← pos_foot hj', ← pos_head hj'] at hm
  rcases hl with hl | hl <;> rcases hl' with hl' | hl' <;> rw [hl, hl'] at hm
  exacts [hm, hm.symm.flip.symm, hm.flip, hm.flip.symm.flip.symm]

private theorem wellFormed : WellFormed (grid n m e) := by
  refine ⟨⟨nodup_links, fun x hx => ⟨(links_lt hx).1, (links_lt hx).2, fun h => ?_, fun hy => ?_⟩⟩,
    bipartite, planar⟩
  · exact (links_mod hx).1.not_ge (h ▸ (links_mod hx).2)
  · exact (links_mod hy).1.not_ge (links_mod hx).2

/-! ### Star colorings of the grid -/

/-- Two vertices with three common neighbors get different colors in a star 3-coloring. -/
private theorem ne_of_common {V : Type*} {G : SimpleGraph V} {C : G.Coloring (Fin 3)}
    (hC : IsStarColoring C) {u v : V} (huv : u ≠ v) {f : Fin 3 → V} (hf : Function.Injective f)
    (hu : ∀ c, G.Adj u (f c)) (hv : ∀ c, G.Adj v (f c)) : C u ≠ C v := by
  intro h
  obtain ⟨c, d, hcd, he⟩ : ∃ c d, c ≠ d ∧ C (f c) = C (f d) := by
    by_contra! H
    have hinj : Function.Injective fun c => C (f c) := fun c d h => by_contra fun hn => H c d hn h
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj (C u)
    exact C.valid (hu c) hc.symm
  exact hC (hu c) (hv c).symm (hv d) huv (hu d).ne (hf.ne hcd) ⟨h, he⟩

set_option synthInstance.maxSize 1000 in
/-- In a proper 3-coloring of the first 24 joins, opposite corners get equal colors. Join 24 makes
all four colors equal, and join 25 makes neighboring corners differ. The variables are the hub `z`,
the rim `a₀, …, a₃`, the outer vertices `b₀, …, b₃` and the corners, and the hypotheses are the
joins in their order. -/
private theorem crossing : ∀ z a₀ : Fin 3,
    z ≠ a₀ → ∀ a₁, a₀ ≠ a₁ → ∀ b₀, a₀ ≠ b₀ → ∀ top, top ≠ a₀ → top ≠ b₀ → ∀ right, right ≠ b₀ →
    z ≠ a₁ → ∀ a₂, a₁ ≠ a₂ → ∀ b₁, a₁ ≠ b₁ → right ≠ a₁ → right ≠ b₁ → ∀ bottom, bottom ≠ b₁ →
    z ≠ a₂ → ∀ a₃, a₂ ≠ a₃ → ∀ b₂, a₂ ≠ b₂ → bottom ≠ a₂ → bottom ≠ b₂ → ∀ left, left ≠ b₂ →
    z ≠ a₃ → a₃ ≠ a₀ → ∀ b₃, a₃ ≠ b₃ → left ≠ a₃ → left ≠ b₃ → top ≠ b₃ →
    top = bottom ∧ left = right ∧ (a₂ ≠ left → top = left) ∧ (a₀ ≠ b₃ → top ≠ left) := by
  decide +kernel

private theorem tile_colors {g : Loc → Fin 3} {t : ℕ}
    (h : ∀ i : Fin 26, i.val < 24 ∨ i.val = t → g (join i).1 ≠ g (join i).2) :
    g (0, 0, 0) = g (1, 0, 0) ∧ g (0, 0, 1) = g (0, 1, 1) ∧
      (t = 24 → g (0, 0, 0) = g (0, 0, 1)) ∧ (t = 25 → g (0, 0, 0) ≠ g (0, 0, 1)) := by
  have h' (i : Fin 24) := h (i.castLE (by decide)) (.inl i.isLt)
  have key := crossing _ _ (h' 0) _ (h' 1) _ (h' 2) _ (h' 3) (h' 4) _ (h' 5) (h' 6) _ (h' 7) _
    (h' 8) (h' 9) (h' 10) _ (h' 11) (h' 12) _ (h' 13) _ (h' 14) (h' 15) (h' 16) _ (h' 17) (h' 18)
    (h' 19) _ (h' 20) (h' 21) (h' 22) (h' 23)
  exact ⟨key.1, key.2.1, fun ht => key.2.2.1 (h 24 (.inr ht.symm)),
    fun ht => key.2.2.2 (h 25 (.inr ht.symm))⟩

/-- A star 3-coloring of the grid gives a proper 3-coloring of the graph with the edges `e r`. -/
private theorem coloring_of_star (he : ∀ r < m, (e r).1 < n ∧ (e r).2 < n ∧ (e r).1 ≠ (e r).2)
    (h : StarThreeColorabilityPlanarBipartiteFeasible (grid n m e)) :
    ∃ c : ℕ → Fin 3, ∀ r < m, c (e r).1 ≠ c (e r).2 := by
  obtain ⟨C, hC⟩ := h
  let D (x : ℕ) : Fin 3 := if hx : x < (grid n m e).1 then C ⟨x, hx⟩ else 0
  have tile {r j : ℕ} (hr : r < m) (hj : j < n) :=
    tile_colors (g := fun p => D (place (n + 1) r j p)) (t := extra (e r) j) fun i hi => by
      have hl (c : Fin 3) (s : Bool) : link (n + 1) r j (i, c, s) ∈ links n m e :=
        mem_links.mpr ⟨r, hr, j, hj, _, mem_arcs.mpr hi, rfl⟩
      have hu : place (n + 1) r j (join i).1 < _ := (links_lt (hl 0 true)).1
      have hv : place (n + 1) r j (join i).2 < _ := (links_lt (hl 0 false)).1
      simp only [D, hu, hv, dite_true]
      refine ne_of_common hC (f := fun c => ⟨_, (links_lt (hl c true)).2⟩) (fun hx => ?_)
        (fun c d hcd => ?_) (fun c => (adj_iff _ _).mpr (.inl (hl c true)))
        fun c => (adj_iff _ _).mpr (.inl (hl c false))
      · simpa using (link_inj (a := (i, 0, true)) (a' := (i, 0, false)) hj hj
          (Prod.ext (congrArg Fin.val hx) rfl)).2.2
      · have := congrArg Fin.val hcd
        simp only [link, vtx, head] at this
        exact Fin.ext (by omega)
  have col {j : ℕ} (hj : j < n) : ∀ r ≤ m, D (vtx (n + 1) r j 0) = D (vtx (n + 1) 0 j 0) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih => exact (tile hr hj).1.symm.trans (ih (Nat.le_of_lt hr))
  have row {r : ℕ} (hr : r < m) : ∀ j ≤ n, D (vtx (n + 1) r j 1) = D (vtx (n + 1) r 0 1) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => exact (tile hr hj).2.1.symm.trans (ih (Nat.le_of_lt hj))
  refine ⟨fun j => D (vtx (n + 1) 0 j 0), fun r hr hc => ?_⟩
  obtain ⟨hu, hv, hne⟩ := he r hr
  have h₁ := (tile hr hu).2.2.1 (by simp [extra])
  have h₂ := (tile hr hv).2.2.2 (by simp [extra, hne.symm])
  exact h₂ (calc
    _ = D (vtx (n + 1) 0 (e r).2 0) := col hv r hr.le
    _ = D (vtx (n + 1) r (e r).1 0) := hc.symm.trans (col hu r hr.le).symm
    _ = D (vtx (n + 1) r (e r).1 1) := h₁
    _ = _ := (row hr _ hu.le).trans (row hr _ hv.le).symm)

/-- The colors of the first 11 vertices of a tile with the color `c` at the top corner and `h` at
the left corner. -/
private def tone (c h : Fin 3) : ℕ → Fin 3
  | 0 => c
  | 1 => h
  | 2 => if c = h then c else -(c + h)
  | 3 | 5 => if c = h then c + 1 else h
  | 4 | 6 => if c = h then c + 2 else c
  | 7 | 9 => if c = h then c + 2 else -(c + h)
  | _ => if c = h then c + 1 else -(c + h)

private theorem tone_join : ∀ c h : Fin 3, ∀ i : Fin 26,
    (i.val < 24 ∨ i.val = 24 ∧ c = h ∨ i.val = 25 ∧ c ≠ h) →
      tone c h (join i).1.2.2 ≠ tone c h (join i).2.2.2 := by
  decide +kernel

/-- The color of vertex number `x` when column `j` has the color `c j` and row `r` has the color
`h r`. A middle vertex gets the color that the ends of its join do not have. -/
private def paint (w : ℕ) (c h : ℕ → Fin 3) (x : ℕ) : Fin 3 :=
  let t := tone (c (x / 89 % w)) (h (x / 89 / w))
  let p := join (Fin.ofNat 26 ((x % 89 - 11) / 3))
  if x % 89 < 11 then t (x % 89) else -(t p.1.2.2 + t p.2.2.2)

private theorem paint_foot (c h : ℕ → Fin 3) (hj : j < n) (a : Arc) :
    paint (n + 1) c h (link (n + 1) r j a).1 = tone (c j) (h r) (foot a).2.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := foot_spec (r := r) hj a
  obtain ⟨hk, hf⟩ := foot_cases a
  simp only [paint, h₁, h₂, h₃, hk, ite_true]
  rcases hf with hf | hf | hf <;> rw [hf] <;> rfl

private theorem paint_head (c h : ℕ → Fin 3) (hj : j < n) (a : Arc) :
    paint (n + 1) c h (link (n + 1) r j a).2 =
      -(tone (c j) (h r) (join a.1).1.2.2 + tone (c j) (h r) (join a.1).2.2.2) := by
  obtain ⟨h₁, h₂, h₃⟩ := head_spec (r := r) hj a
  have hi : Fin.ofNat 26 ((head a - 11) / 3) = a.1 := by
    ext
    simp only [Fin.ofNat, head]
    omega
  simp only [paint, h₁, h₂, h₃, hi, (head_lt a).1.not_gt, ite_false]

/-- A proper 3-coloring of the graph with the edges `e r` gives a star 3-coloring of the grid. -/
private theorem star_of_coloring {c : ℕ → Fin 3} (hc : ∀ r < m, c (e r).1 ≠ c (e r).2) :
    StarThreeColorabilityPlanarBipartiteFeasible (grid n m e) := by
  let h (r : ℕ) := c (e r).1
  let D := paint (n + 1) c h
  have tile {r j : ℕ} (hr : r < m) {i : Fin 26} (hi : i.val < 24 ∨ i.val = extra (e r) j) :
      tone (c j) (h r) (join i).1.2.2 ≠ tone (c j) (h r) (join i).2.2.2 := by
    refine tone_join _ _ _ ?_
    unfold extra at hi
    split_ifs at hi with h₁ h₂
    · exact hi.imp_right fun hi => .inl ⟨hi, congrArg c h₁⟩
    · exact hi.imp_right fun hi => .inr ⟨hi, fun he => hc r hr (he.symm.trans (congrArg c h₂))⟩
    · exact .inl (by omega)
  have proper {x : ℕ × ℕ} (hx : x ∈ links n m e) : D x.1 ≠ D x.2 := by
    obtain ⟨r, hr, j, hj, a, ha, rfl⟩ := mem_links.mp hx
    have third : ∀ s t : Fin 3, s ≠ t → s ≠ -(s + t) ∧ t ≠ -(s + t) := by decide
    obtain ⟨h₁, h₂⟩ := third _ _ (tile hr (mem_arcs.mp ha))
    simp only [D, paint_foot _ _ hj, paint_head _ _ hj, foot]
    cases a.2.2
    exacts [h₂, h₁]
  -- The two neighbors of a middle vertex are the ends of a join.
  have ends {u v x : Fin (grid n m e).1} (hx : 11 ≤ x.val % 89)
      (hu : (Graph (grid n m e)).Adj u x) (hv : (Graph (grid n m e)).Adj v x) (huv : u ≠ v) :
      D u ≠ D v := by
    have hu := ((adj_iff u x).mp hu).resolve_right fun h => (links_mod h).1.not_ge hx
    have hv := ((adj_iff v x).mp hv).resolve_right fun h => (links_mod h).1.not_ge hx
    obtain ⟨r, hr, j, hj, ⟨i, d, s⟩, ha, h₁⟩ := mem_links.mp hu
    obtain ⟨r', -, j', hj', ⟨i', d', s'⟩, -, h₂⟩ := mem_links.mp hv
    obtain ⟨p₁, p₂, p₃⟩ := head_spec (r := r) hj (i, d, s)
    obtain ⟨q₁, q₂, q₃⟩ := head_spec (r := r') hj' (i', d', s')
    have hu := paint_foot c h (r := r) hj (i, d, s)
    have hv := paint_foot c h (r := r') hj' (i', d', s')
    rw [h₁] at p₁ p₂ p₃ hu
    rw [h₂] at q₁ q₂ q₃ hv
    obtain rfl : r = r' := p₁.symm.trans q₁
    obtain rfl : j = j' := p₂.symm.trans q₂
    simp only [head] at p₃ q₃
    obtain rfl : i = i' := Fin.ext (by omega)
    have ht := tile hr (mem_arcs.mp ha)
    have hs : s ≠ s' := by
      rintro rfl
      exact huv (Fin.ext ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂)))
    simp only [D, hu, hv]
    cases s <;> cases s'
    exacts [absurd rfl hs, ht.symm, ht, absurd rfl hs]
  refine ⟨Coloring.mk (fun x => D x.val) fun {x y} h =>
    ((adj_iff x y).mp h).elim proper fun h => (proper h).symm, ?_⟩
  rintro u x v y hux hxv hvy huv - hxy ⟨h₁, h₂⟩
  by_cases hx : 11 ≤ x.val % 89
  · exact ends hx hux hxv.symm huv h₁
  · refine ends ?_ hxv hvy.symm hxy h₂
    exact ((adj_iff x v).mp hxv).elim (fun h => (links_mod h).2) fun h => absurd (links_mod h).2 hx

private theorem feasible_iff (he : ∀ r < m, (e r).1 < n ∧ (e r).2 < n ∧ (e r).1 ≠ (e r).2) :
    StarThreeColorabilityPlanarBipartiteFeasible (grid n m e) ↔
      ∃ c : ℕ → Fin 3, ∀ r < m, c (e r).1 ≠ c (e r).2 :=
  ⟨coloring_of_star he, fun ⟨_, hc⟩ => star_of_coloring hc⟩

/-! ### Writing the grid in polynomial time -/

open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

-- The binary CSP of a graph is encoded as a frame that holds one frame for each vertex, followed by
-- one frame for each edge `(u, v)`, which starts with the frames of `u` and `v`.
private def cols (s : Bits) : ℕ := (marks [false] (firstFrame s)).length
private def rows (s : Bits) : ℕ := (marks [false] (afterFrame s)).length
private def edgeAt (s : Bits) (r : ℕ) : ℕ × ℕ :=
  let t := frameAt (bitEncode r) (afterFrame s)
  (decodeNat (firstFrame t), decodeNat (firstFrame (afterFrame t)))

private def gridCode (s : Bits) : Bits := bitEncode (grid (cols s) (rows s) (edgeAt s))

/-- The encoding of the edges that the arcs `l` give in the tile in row `r` and column `j`. -/
private def tileCode (w r j : ℕ) (l : List Arc) : Bits :=
  l.flatMap fun a => delimit (bitEncode (link w r j a))

private theorem encode_links (n m : ℕ) (e : ℕ → ℕ × ℕ) : bitEncode (links n m e) =
    (List.range m).flatMap fun r => (List.range n).flatMap fun j =>
      if decide (j = (e r).1) then tileCode (n + 1) r j (arcs 24)
      else if decide (j = (e r).2) then tileCode (n + 1) r j (arcs 25)
      else tileCode (n + 1) r j (arcs 0) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, links, List.sigma,
    List.flatMap_map, List.flatMap_assoc, decide_eq_true_eq]
  refine List.flatMap_congr fun r _ => List.flatMap_congr fun j _ => ?_
  unfold extra
  split_ifs <;> rfl

private theorem poly_tileCode {w r j : Bits → ℕ} (hw : PolyCount w) (hr : PolyCount r)
    (hj : PolyCount j) (l : List Arc) : IsPolyTime fun s => tileCode (w s) (r s) (j s) l := by
  have hv {r j : Bits → ℕ} (hr : PolyCount r) (hj : PolyCount j) (k : ℕ) :
      IsPolyTime fun s => bitEncode (vtx (w s) (r s) (j s) k) :=
    (((PolyCount.const 89).mul ((hw.mul hr).add hj)).add (.const k)).binary
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
    exact polyAppend ((polyPack (hv (hr.add (.const _)) (hj.add (.const _)) _)
      (hv hr hj _)).comp polyDelimit) ih

private theorem poly_gridCode : IsPolyTime gridCode := by
  have hc : PolyCount cols := .length (polyFirstFrame.comp (polyBlocks _ _ _))
  have hm : PolyCount rows := .length (polyAfterFrame.comp (polyBlocks _ _ _))
  have hl : IsPolyTime fun s => bitEncode (links (cols s) (rows s) (edgeAt s)) := by
    simp only [encode_links]
    refine polyFlatMapRange hm (polyFlatMapRange (f := fun s j => _) (polyAfterFrame.comp hc) ?_)
    -- The input of the inner loop is a frame of length `j`, a frame of length `r` and `s`.
    have hs := polyAfterFrame.comp polyAfterFrame
    have hj := PolyCount.length polyFirstFrame
    have hr := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    have hw := PolyCount.add (hs.comp hc) (.const 1)
    have ht := polyFrameAt hr.binary (hs.comp polyAfterFrame)
    have hu := polyNatEq hj.binary (ht.comp polyFirstFrame)
    have hv := polyNatEq hj.binary ((ht.comp polyAfterFrame).comp polyFirstFrame)
    simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at hu hv
    exact polyIte hu (poly_tileCode hw hr hj _) (polyIte hv (poly_tileCode hw hr hj _)
      (poly_tileCode hw hr hj _))
  exact polyPack ((PolyCount.const 89).mul
    ((hc.add (.const 1)).mul (hm.add (.const 1)))).binary hl

private theorem gridCode_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    starThreeColorabilityPlanarBipartiteDec (gridCode (reduceCsp (encodeE n es))) = true ↔
      ∃ c, ColProper c es := by
  classical
  let s := bitEncode (cspOfGraph n es)
  have hs : s = delimit (bitEncode (List.replicate n cspColors)) ++
      bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)) := rfl
  have count {α : Type} [BitstringEncoding α] (l : List α) :
      (marks [false] (bitEncode l)).length = l.length :=
    (congrArg List.length (marks_frames (l.map bitEncode) [false])).trans (by simp)
  have hc : cols s = n := by simp [cols, hs, count]
  have hm : rows s = es.length := by simp [rows, hs, count]
  have hr (r : ℕ) (hr : r < es.length) : edgeAt s r = es[r] := by
    have hj : decodeNat (bitEncode r) = r := decode_encodeNat r
    have h := frameAt_decode (x := afterFrame s) (j := bitEncode r)
      (as := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
      (by rw [hs, afterFrame_delimit, bitDecode_bitEncode]) (by simpa [hj] using hr)
    simp only [hj, List.getElem_map] at h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    exact Prod.ext (Option.some.inj h₁) (Option.some.inj (decode_pair_fields h₂).1)
  have hw : gridCode (reduceCsp (encodeE n es)) = bitEncode (grid n es.length (edgeAt s)) := by
    rw [reduceCsp, decodeE_encodeE]
    change bitEncode (grid (cols s) (rows s) (edgeAt s)) = _
    rw [hc, hm]
  rw [hw, starThreeColorabilityPlanarBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right wellFormed, feasible_iff fun r h => hr r h ▸ hb _ (List.getElem_mem h)]
  refine exists_congr fun c => ⟨fun h p hp => ?_, fun h r h' => hr r h' ▸ h _ (List.getElem_mem h')⟩
  obtain ⟨r, h', rfl⟩ := List.mem_iff_getElem.mp hp
  exact hr r h' ▸ h r h'

/-- **SAT reduces to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Albertson, Chappell, Kierstead, Kündgen and Ramamurthi
(2004), Theorem 7.2. -/
public theorem satDec_polyManyOneRed_starThreeColorabilityPlanarBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec starThreeColorabilityPlanarBipartiteDec := by
  refine ⟨_, (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp poly_gridCode, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Bool.eq_iff_iff, satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he,
    gridCode_correct hb, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  exact and_iff_right fun e h => ⟨(hb e h).1, (hb e h).2.1⟩

end MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite
