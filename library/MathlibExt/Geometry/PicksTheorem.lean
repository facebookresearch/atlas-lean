/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/PicksTheorem.lean` (leanprover/lean-eval), problem `pick`, at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest `manifests/problems/pick.toml`, rev 1,
submitter Kim Morrison, status archived): the definitions `toPlane`, `latPoly`, `inside`, `area`,
`Adjacent`, `IsSimple`, `boundaryPts` and `interiorPts` and the statement of `pick`, with the
docstrings they had in the former wanted module `WantedExt/Geometry/PicksTheoremWanted.lean`.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these portions
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). Changes made: converted each
`@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, and placed the declarations in the
`MathlibExt.Geometry.PicksTheoremWanted` namespace. Mathematical statements are unchanged.
Later change (ATLAS, 2026): the `theorem_wanted` was proved and the declarations moved from
`WantedExt/Geometry/PicksTheoremWanted.lean` to this `MathlibExt` module with unchanged names,
statements and docstrings, and the imports of `Batteries.Util.ProofWanted` and of all of Mathlib
were replaced by narrower Mathlib imports.

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of `pick`, the
private definitions and lemmas it uses, the module documentation and the linter options.
-/
module

public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Data.Fin.CyclicCoordinates
import MathlibExt.Topology.Inside
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Pick's theorem

`pick` (Pick 1899): a simple lattice polygon has area `I + B/2 − 1`, with `I`/`B`
the interior/boundary lattice-point counts. The polygon need not be convex.

## Main definitions

* `latPoly v`: the polygon with vertices the lattice points `v i`; `IsSimple`: simple polygons.
* `inside S`: the points off `S` whose component in the complement of `S` is bounded; `area S` is
  the Lebesgue measure of `inside S`.
* `boundaryPts v`, `interiorPts v`: the numbers of lattice points on and inside the polygon.

## Main results

* `pick`: the area enclosed by a simple lattice polygon with at least three vertices is
  `interiorPts v + boundaryPts v / 2 - 1`.

## Proof outline

The proof does not cut the polygon along diagonals. It weights every point `q` of the plane by the
number of times the polygon winds around it, where the turn between two directions is measured by
the two horizontal directions, each of weight `1/2`, instead of by the angle. This `turn` takes
values in `{0, ±1/4, ±1/2}`, and it is additive on every open half plane, as the angle is.

* **Moving the viewpoint** (`turn_quad`). For disjoint segments `[a, b]` and `[c, d]`, going from
  `a` to `b` changes the turn of `[c, d]` by as much as going from `c` to `d` changes the turn of
  `[a, b]`. Summed over the edges `[c, d]` of a closed polygon, the right-hand side telescopes. So
  the winding is constant along a segment which misses the polygon. For a simple polygon it takes
  one value `c` on all open edges, and at a vertex it is `c` minus the turn of the polygon there.
  Beside an open edge it is `c + 1/2` on the left and `c - 1/2` on the right.
* **Jordan curve theorem** (`IsSimpleCycle.classify`). Push the polygon off itself to the left and
  to the right, by a small amount. Both offset polygons miss the polygon, and every point off the
  polygon is joined to one of them in the complement. The winding vanishes far away, so `c = ±1/2`,
  the winding is `0` on the unbounded component of the complement, and the only other component is
  bounded with winding `τ = 2c = ±1`.
* **Total turning** (`turning_identity`). Summing `turn_quad` over all pairs of edges in two ways
  shows that the turns of the polygon at its vertices add up to `2c = τ`. So the winding sums over
  the lattice points to `τ I + (τ/2) B - τ`.
* **Integral and lattice sum** (`integral_winding_eq_finsum`). Both the integral over the plane and
  the sum over the lattice of the winding of a lattice triangle are alternating, additive under
  subdivision and invariant under lattice translations and under `x ↦ -x`. This forces them to be a
  multiple of the determinant of the triangle (`cocycle_eq_det`), and the unit square gives the
  same multiple for both. So for every closed lattice polygon the integral of the winding equals
  its sum over the lattice. For a simple polygon the integral is `τ` times the enclosed area.

## Implementation notes

The definitions and the statement keep the full names they had in the former wanted module, so the
namespace still reads `PicksTheoremWanted` and repeats `Geometry`; the `dupNamespace` linter is
turned off for these declarations only. `inside` is the planar case of `Set.inside` of
`MathlibExt.Topology.Inside`. For a convex lattice polygon given as a convex hull, see also
`MetaMathlibExt.pick_convex_lattice_polygon`.

## References

* G. Pick, *Geometrisches zur Zahlenlehre* (1899) (not read; unverified).
* O. Knill, *Some fundamental theorems in mathematics*, §154 (not read; unverified).

These are the sources cited by problem `pick` of the lean-eval benchmark (leanprover/lean-eval),
from which the definitions and the statement are taken. The proof is derived here.
-/

@[expose] public section

namespace MathlibExt.Geometry.PicksTheoremWanted
namespace Geometry.PicksTheorem

open MeasureTheory

set_option linter.dupNamespace false in
/-- **Lattice points in the plane.** The map $\mathbb{Z}^2 \to \mathbb{R}^2$ sending a lattice
point $(a, b)$ to the point $(a, b)$ of the real plane. -/
def toPlane (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

set_option linter.dupNamespace false in
/-- **Lattice polygon.** Given integer points $v_0, \dots, v_{n-1} \in \mathbb{Z}^2$, the lattice
polygon on $v$ is the polygon in $\mathbb{R}^2$ with $n$ vertices whose $i$-th vertex is $v_i$,
viewed as a point of $\mathbb{R}^2$. -/
def latPoly {n : ℕ} (v : Fin n → ℤ × ℤ) : Polygon (ℝ × ℝ) n :=
  ⟨fun i => toPlane (v i)⟩

set_option linter.dupNamespace false in
/-- **Region enclosed by a planar set.** For a set $S \subseteq \mathbb{R}^2$, the region enclosed
by $S$ is the set of points $x \notin S$ whose connected component in the complement
$\mathbb{R}^2 \setminus S$ is bounded. For a simple closed curve $S$ this is the Jordan interior. -/
def inside (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

set_option linter.dupNamespace false in
/-- **Enclosed area.** The area enclosed by a set $S \subseteq \mathbb{R}^2$ is the Lebesgue
measure, as a real number, of the region enclosed by $S$ (the points $x \notin S$ whose connected
component in $\mathbb{R}^2 \setminus S$ is bounded); it is taken to be $0$ when that measure is
infinite. -/
noncomputable def area (S : Set (ℝ × ℝ)) : ℝ := (volume (inside S)).toReal

set_option linter.dupNamespace false in
/-- **Cyclically adjacent indices.** Two indices $i, j \in \{0, \dots, n-1\}$ are adjacent when
$j \equiv i + 1 \pmod n$ or $i \equiv j + 1 \pmod n$. -/
def Adjacent {n : ℕ} (i j : Fin n) : Prop :=
  finRotate n i = j ∨ finRotate n j = i

set_option linter.dupNamespace false in
/-- **Simple polygon.** A polygon in $\mathbb{R}^2$ with vertices $p_0, \dots, p_{n-1}$ (indices
taken mod $n$) and edges the segments $e_i = [p_i, p_{i+1}]$ is simple when consecutive vertices
are distinct ($p_i \ne p_{i+1}$ for all $i$), any two edges $e_i$ and $e_j$ with $i \ne j$,
$j \not\equiv i + 1$ and $i \not\equiv j + 1 \pmod n$ are disjoint, and every two consecutive
edges meet only in their common vertex: $e_i \cap e_{i+1} = \{p_{i+1}\}$ for all $i$. -/
def IsSimple {n : ℕ} (poly : Polygon (ℝ × ℝ) n) : Prop :=
  poly.HasNondegenerateEdges ∧
  (∀ i j : Fin n, i ≠ j → ¬ Adjacent i j →
      Disjoint (poly.edgeSet ℝ i) (poly.edgeSet ℝ j)) ∧
  (∀ i : Fin n, poly.edgeSet ℝ i ∩ poly.edgeSet ℝ (finRotate n i)
      = {poly (finRotate n i)})

set_option linter.dupNamespace false in
/-- **Number of boundary lattice points.** For integer points
$v_0, \dots, v_{n-1} \in \mathbb{Z}^2$, the number of lattice points $z \in \mathbb{Z}^2$ that lie
on the boundary (the union of the edges) of the lattice polygon on $v$. -/
noncomputable def boundaryPts {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  Nat.card {z : ℤ × ℤ | toPlane z ∈ (latPoly v).boundary (R := ℝ)}

set_option linter.dupNamespace false in
/-- **Number of interior lattice points.** For integer points
$v_0, \dots, v_{n-1} \in \mathbb{Z}^2$, the number of lattice points $z \in \mathbb{Z}^2$ that lie
in the region enclosed by the boundary of the lattice polygon on $v$, that is, the points off the
boundary whose connected component in its complement is bounded. -/
noncomputable def interiorPts {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  Nat.card {z : ℤ × ℤ | toPlane z ∈ inside ((latPoly v).boundary (R := ℝ))}

section Proof

open Filter Set Topology

/-! ### The turn from one direction to another -/

/-- The cross product of two vectors of the plane. -/
private def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private theorem cross_swap (u v : ℝ × ℝ) : cross v u = -cross u v := by unfold cross; ring

private theorem cross_self (u : ℝ × ℝ) : cross u u = 0 := by unfold cross; ring

private theorem cross_add_right (d u v : ℝ × ℝ) : cross d (u + v) = cross d u + cross d v := by
  simp only [cross, Prod.fst_add, Prod.snd_add]; ring

private theorem cross_sub_right (d u v : ℝ × ℝ) : cross d (u - v) = cross d u - cross d v := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem cross_smul_right (r : ℝ) (d u : ℝ × ℝ) : cross d (r • u) = r * cross d u := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem cross_neg_right (d u : ℝ × ℝ) : cross d (-u) = -cross d u := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring

private theorem cross_add_left (d u v : ℝ × ℝ) : cross (u + v) d = cross u d + cross v d := by
  simp only [cross, Prod.fst_add, Prod.snd_add]; ring

private theorem cross_sub_left (d u v : ℝ × ℝ) : cross (u - v) d = cross u d - cross v d := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem cross_smul_left (r : ℝ) (d u : ℝ × ℝ) : cross (r • d) u = r * cross d u := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The turn from the direction of `u` to the direction of `v`, as a fraction of a full turn and
positive counterclockwise. The full turn is carried by the two horizontal directions, each of
weight `1 / 2`: the shorter arc from `u` to `v` counts the horizontal directions inside it and
half of one at which it starts or ends. The turn is `0` if `u` and `v` are parallel, antiparallel
or zero. -/
private noncomputable def turn (u v : ℝ × ℝ) : ℝ :=
  |Real.sign u.2 - Real.sign v.2| * Real.sign (cross u v) / 4

private theorem turn_swap (u v : ℝ × ℝ) : turn v u = -turn u v := by
  rw [turn, turn, cross_swap, Real.sign_neg, abs_sub_comm]; ring

private theorem turn_neg_neg (u v : ℝ × ℝ) : turn (-u) (-v) = turn u v := by
  have h : cross (-u) (-v) = cross u v := by simp [cross]
  rw [turn, turn, h, Prod.snd_neg, Prod.snd_neg, Real.sign_neg, Real.sign_neg, neg_sub_neg,
    abs_sub_comm]

private theorem turn_of_cross {u v : ℝ × ℝ} (h : cross u v = 0) : turn u v = 0 := by
  simp [turn, h]

private theorem turn_zero_left (v : ℝ × ℝ) : turn 0 v = 0 := turn_of_cross (by simp [cross])

private theorem turn_zero_right (v : ℝ × ℝ) : turn v 0 = 0 := turn_of_cross (by simp [cross])

private theorem sign_mul_of_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Real.sign (r * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hr h)]
  · rw [mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hr h)]

private theorem turn_smul_left {r : ℝ} (hr : 0 < r) (u v : ℝ × ℝ) : turn (r • u) v = turn u v := by
  rw [turn, turn, cross_smul_left, Prod.smul_snd, smul_eq_mul, sign_mul_of_pos hr,
    sign_mul_of_pos hr]

private theorem turn_smul_right {r : ℝ} (hr : 0 < r) (u v : ℝ × ℝ) :
    turn u (r • v) = turn u v := by
  rw [turn_swap, turn_smul_left hr, ← turn_swap]

/-- On the open half plane to the left of `d` the turn is a difference, so it is additive. -/
private theorem turn_eq_sub {d u v : ℝ × ℝ} (hu : 0 < cross d u) (hv : 0 < cross d v) :
    turn u v = turn d v - turn d u := by
  have key : cross d u * v.2 - cross d v * u.2 + cross u v * d.2 = 0 := by unfold cross; ring
  unfold turn
  rw [Real.sign_of_pos hu, Real.sign_of_pos hv]
  generalize cross d u = A at *
  generalize cross d v = B at *
  generalize cross u v = C at *
  generalize u.2 = x at *
  generalize v.2 = y at *
  generalize d.2 = z at *
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    rcases lt_trichotomy z 0 with hz | hz | hz <;> rcases lt_trichotomy C 0 with hC | hC | hC <;>
    first
      | (exfalso; subst_vars; nlinarith)
      | (subst_vars; norm_num [Real.sign_of_neg, Real.sign_of_pos, *])

private theorem turn_add_turn (u w : ℝ × ℝ) : turn u (u + w) + turn (u + w) w = turn u w := by
  rcases lt_trichotomy (cross u w) 0 with h | h | h
  · have h1 : 0 < cross (w - u) u := by rw [cross_sub_left, cross_self, cross_swap]; linarith
    have h2 : 0 < cross (w - u) w := by rw [cross_sub_left, cross_self]; linarith
    have h3 : 0 < cross (w - u) (u + w) := by rw [cross_add_right]; linarith
    rw [turn_eq_sub h1 h3, turn_eq_sub h3 h2, turn_eq_sub h1 h2]; ring
  · have h1 : cross u (u + w) = 0 := by rw [cross_add_right, cross_self, h, add_zero]
    have h2 : cross (u + w) w = 0 := by rw [cross_add_left, cross_self, h, add_zero]
    rw [turn_of_cross h, turn_of_cross h1, turn_of_cross h2, add_zero]
  · have h1 : 0 < cross (u - w) u := by rw [cross_sub_left, cross_self, cross_swap]; linarith
    have h2 : 0 < cross (u - w) w := by rw [cross_sub_left, cross_self]; linarith
    have h3 : 0 < cross (u - w) (u + w) := by rw [cross_add_right]; linarith
    rw [turn_eq_sub h1 h3, turn_eq_sub h3 h2, turn_eq_sub h1 h2]; ring

/-- Opposite directions differ by half a turn. -/
private theorem turn_add_turn_neg {u w : ℝ × ℝ} (h : 0 < cross u w) :
    turn u w + turn w (-u) = 1 / 2 := by
  have h2 : cross w (-u) = cross u w := by rw [cross_neg_right, ← cross_swap]
  have h3 : u.2 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra! hcon
    simp [cross, hcon.1, hcon.2] at h
  unfold turn
  rw [h2, Real.sign_of_pos h, Prod.snd_neg, Real.sign_neg]
  rcases Real.sign_apply_eq u.2 with h4 | h4 | h4 <;>
    rcases Real.sign_apply_eq w.2 with h5 | h5 | h5 <;> simp only [h4, h5] <;> norm_num
  rw [Real.sign_eq_zero_iff] at h4 h5
  tauto

private theorem turn_triangle_of_pos {u w : ℝ × ℝ} (h : 0 < cross u w) :
    turn u w + turn (w - u) (-u) + turn (-w) (u - w) = 1 / 2 := by
  have h1 : turn (-w) (u - w) = turn w (w - u) := by rw [← turn_neg_neg, neg_neg, neg_sub]
  have h0 : cross w u = -cross u w := cross_swap u w
  have h2 : 0 < cross (u + w) w := by rw [cross_add_left, cross_self]; linarith
  have h3 : 0 < cross (u + w) (w - u) := by
    rw [cross_sub_right, cross_add_left, cross_add_left, cross_self, cross_self]; linarith
  have h4 : 0 < cross (u + w) (-u) := by
    rw [cross_neg_right, cross_add_left, cross_self]; linarith
  have h5 := turn_add_turn_neg h
  rw [turn_eq_sub h2 h4] at h5
  rw [h1, turn_eq_sub h2 h3, turn_eq_sub h3 h4]; linarith

/-- The three angles of a nondegenerate triangle add up to half a turn. -/
private theorem turn_triangle {u w : ℝ × ℝ} (h : cross u w ≠ 0) :
    turn u w + turn (w - u) (-u) + turn (-w) (u - w) = Real.sign (cross u w) / 2 := by
  rcases h.lt_or_gt with h | h
  · have h1 := turn_triangle_of_pos (u := w) (w := u) (by rw [cross_swap]; linarith)
    rw [turn_swap u w, turn_swap (-w) (u - w), turn_swap (w - u) (-u)] at h1
    rw [Real.sign_of_neg h]; linarith
  · rw [Real.sign_of_pos h, turn_triangle_of_pos h]

private theorem isCompact_segment (a b : ℝ × ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Disjoint segments are strictly separated by a line of some direction `e`. -/
private theorem exists_separating {a b c d : ℝ × ℝ}
    (h : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∃ e : ℝ × ℝ, ∃ κ : ℝ, cross e a < κ ∧ cross e b < κ ∧ κ < cross e c ∧ κ < cross e d := by
  obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_segment a b)
    (isCompact_segment a b) (convex_segment c d) (isCompact_segment c d).isClosed h
  have hf : ∀ x : ℝ × ℝ, f x = cross (f (0, 1), -f (1, 0)) x := by
    intro x
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]; simp only [cross, smul_eq_mul]; ring
  refine ⟨(f (0, 1), -f (1, 0)), u, ?_, ?_, ?_, ?_⟩ <;> rw [← hf]
  · exact h1 _ (left_mem_segment ℝ a b)
  · exact h1 _ (right_mem_segment ℝ a b)
  · exact h2.trans (h3 _ (left_mem_segment ℝ c d))
  · exact h2.trans (h3 _ (right_mem_segment ℝ c d))

/-- Let `[a, b]` and `[c, d]` be disjoint. Moving the viewpoint from `a` to `b` changes the turn of
`[c, d]` by as much as moving it from `c` to `d` changes the turn of `[a, b]`. -/
private theorem turn_quad {a b c d : ℝ × ℝ} (h : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    turn (c - b) (d - b) - turn (c - a) (d - a) =
      turn (a - d) (b - d) - turn (a - c) (b - c) := by
  obtain ⟨e, κ, ha, hb, hc, hd⟩ := exists_separating h
  have h1 : 0 < cross e (c - a) := by rw [cross_sub_right]; linarith
  have h2 : 0 < cross e (c - b) := by rw [cross_sub_right]; linarith
  have h3 : 0 < cross e (d - a) := by rw [cross_sub_right]; linarith
  have h4 : 0 < cross e (d - b) := by rw [cross_sub_right]; linarith
  rw [← turn_neg_neg (a - d), ← turn_neg_neg (a - c), neg_sub, neg_sub, neg_sub, neg_sub,
    turn_eq_sub h2 h4, turn_eq_sub h1 h3, turn_eq_sub h3 h4, turn_eq_sub h1 h2]
  ring

/-! ### The winding of a closed polygon -/

/-- The failure of `turn_quad` for a path `[p, x]` of viewpoints and an edge `[a, b]`. -/
private noncomputable def defect (p x a b : ℝ × ℝ) : ℝ :=
  turn (a - x) (b - x) - turn (a - p) (b - p) - (turn (p - b) (x - b) - turn (p - a) (x - a))

private theorem defect_of_disjoint {p x a b : ℝ × ℝ}
    (h : Disjoint (segment ℝ p x) (segment ℝ a b)) : defect p x a b = 0 := by
  rw [defect, turn_quad h, sub_self]

/-- The defect of an edge which ends where the path starts. -/
private theorem defect_end_start (a b x : ℝ × ℝ) : defect b x a b = turn (b - a) (x - b) := by
  rw [defect, sub_self b, turn_zero_right, turn_zero_left, ← turn_neg_neg (a - x), neg_sub,
    neg_sub, ← turn_add_turn (b - a) (x - b), show b - a + (x - b) = x - a by abel]
  ring

/-- The defect of an edge which starts where the path ends. -/
private theorem defect_start_end (p a b : ℝ × ℝ) : defect p a a b = -turn (a - p) (b - a) := by
  rw [defect, sub_self a, turn_zero_right, turn_zero_left, ← turn_neg_neg (p - b), neg_sub,
    neg_sub, ← turn_add_turn (a - p) (b - a), show a - p + (b - a) = b - p by abel]
  ring

/-- The defect of an edge on the line of the path. -/
private theorem defect_line (a e : ℝ × ℝ) (s : ℝ) : defect a (a + s • e) a (a + e) = 0 := by
  rw [defect, turn_of_cross, turn_of_cross, turn_of_cross, turn_of_cross]
  · ring
  all_goals
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring

/-- The defect of an edge which contains the start of the path inside it is the half turn on the
side of the path. -/
private theorem defect_beside {a e x : ℝ × ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : cross e (x - a) ≠ 0) :
    defect (a + t • e) x a (a + e) = Real.sign (cross e (x - a)) / 2 := by
  have h2 : turn (a - (a + t • e)) (a + e - (a + t • e)) = 0 :=
    turn_of_cross (by simp [cross]; ring)
  have h3 : a + t • e - (a + e) = (1 - t) • -e := by ext <;> simp <;> ring
  rw [defect, h2, h3, add_sub_cancel_left, turn_smul_left (by linarith), turn_smul_left h0,
    ← turn_triangle h, show x - a - e = x - (a + e) by abel, show -(x - a) = a - x by abel,
    show e - (x - a) = a + e - x by abel, turn_swap (x - (a + e)) (-e)]
  ring

section Winding

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {v : ι → ℝ × ℝ}

variable (σ v) in
/-- The winding around `q` of the closed polygons with vertices `v i` and edges `[v i, v (σ i)]`,
measured by `turn`. -/
private noncomputable def winding (q : ℝ × ℝ) : ℝ := ∑ i, turn (v i - q) (v (σ i) - q)

private theorem winding_sub (p x : ℝ × ℝ) :
    winding σ v x - winding σ v p = ∑ i, defect p x (v i) (v (σ i)) := by
  have h : ∑ i, (turn (p - v (σ i)) (x - v (σ i)) - turn (p - v i) (x - v i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => turn (p - v i) (x - v i)), sub_self]
  unfold winding defect
  rw [Finset.sum_sub_distrib, h, Finset.sum_sub_distrib, sub_zero]

private theorem winding_eq_of_disjoint {p x : ℝ × ℝ}
    (h : ∀ i, Disjoint (segment ℝ p x) (segment ℝ (v i) (v (σ i)))) :
    winding σ v x = winding σ v p := by
  rw [← sub_eq_zero, winding_sub, Finset.sum_eq_zero fun i _ => defect_of_disjoint (h i)]

/-- The winding vanishes around a point which sees all vertices in an open half plane. -/
private theorem winding_eq_zero {q d : ℝ × ℝ} (h : ∀ i, 0 < cross d (v i - q)) :
    winding σ v q = 0 := by
  unfold winding
  simp_rw [fun i => turn_eq_sub (h i) (h (σ i))]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => turn d (v i - q)), sub_self]

private theorem winding_far {R : ℝ} (hR : ∀ i, ‖v i‖ ≤ R) {x : ℝ × ℝ} (hx : R < ‖x‖) :
    winding σ v x = 0 := by
  have h1 : ∀ i, |(v i).1| ≤ R := fun i => (norm_fst_le (v i)).trans (hR i)
  have h2 : ∀ i, |(v i).2| ≤ R := fun i => (norm_snd_le (v i)).trans (hR i)
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs, lt_abs, lt_abs] at hx
  rcases hx with (hx | hx) | (hx | hx)
  · refine winding_eq_zero (d := (0, 1)) fun i => ?_
    have := abs_le.1 (h1 i)
    simp [cross]; linarith
  · refine winding_eq_zero (d := (0, -1)) fun i => ?_
    have := abs_le.1 (h1 i)
    simp [cross]; linarith
  · refine winding_eq_zero (d := (-1, 0)) fun i => ?_
    have := abs_le.1 (h2 i)
    simp [cross]; linarith
  · refine winding_eq_zero (d := (1, 0)) fun i => ?_
    have := abs_le.1 (h2 i)
    simp [cross]; linarith

omit [Fintype ι] in
variable (v) in
private theorem exists_norm_le [Finite ι] : ∃ R : ℝ, ∀ i, ‖v i‖ ≤ R := by
  obtain ⟨R, hR⟩ := (finite_range v).isBounded.exists_norm_le
  exact ⟨R, fun i => hR (v i) ⟨i, rfl⟩⟩

/-! ### The winding on and beside a simple polygon -/

variable (σ v) in
/-- The union of the edges `[v i, v (σ i)]`. -/
private def curve : Set (ℝ × ℝ) := ⋃ i, segment ℝ (v i) (v (σ i))

variable (σ v) in
/-- The vertices `v i`, in the cyclic order of `σ`, are those of a simple polygon with at least
three vertices. -/
private structure IsSimpleCycle : Prop where
  /-- Consecutive vertices are distinct. -/
  ne : ∀ i, v i ≠ v (σ i)
  /-- Distinct edges which are not consecutive are disjoint. -/
  disjoint : ∀ i j, i ≠ j → σ i ≠ j → σ j ≠ i →
    Disjoint (segment ℝ (v i) (v (σ i))) (segment ℝ (v j) (v (σ j)))
  /-- Consecutive edges meet only in their common vertex. -/
  inter : ∀ i, segment ℝ (v i) (v (σ i)) ∩ segment ℝ (v (σ i)) (v (σ (σ i))) = {v (σ i)}
  /-- No vertex follows itself. -/
  one : ∀ i, σ i ≠ i
  /-- No two vertices follow each other. -/
  two : ∀ i, σ (σ i) ≠ i
  /-- Every vertex is reached from any other. -/
  cyclic : ∀ S : Set ι, S.Nonempty → (∀ k ∈ S, σ k ∈ S) → ∀ k, k ∈ S

private theorem add_smul_mem_segment {a b : ℝ × ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    a + t • (b - a) ∈ segment ℝ a b := by
  rw [segment_eq_image']; exact ⟨t, ⟨h0, h1⟩, rfl⟩

private theorem exists_of_mem_segment {a b x : ℝ × ℝ} (h : x ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + t • (b - a) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, rfl⟩

omit [Fintype ι] in
/-- The piece of an edge from its start to a point before its end meets only the edge itself and
the previous one. -/
private theorem IsSimpleCycle.disjoint_part (h : IsSimpleCycle σ v) {k j : ι} (hj : j ≠ k)
    (hj' : σ j ≠ k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Disjoint (segment ℝ (v k) (v k + t • (v (σ k) - v k))) (segment ℝ (v j) (v (σ j))) := by
  have hsub : segment ℝ (v k) (v k + t • (v (σ k) - v k)) ⊆ segment ℝ (v k) (v (σ k)) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (add_smul_mem_segment h0 h1.le)
  by_cases hjk : σ k = j
  · subst hjk
    rw [Set.disjoint_left]
    intro x hx hx'
    have hx2 : x ∈ ({v (σ k)} : Set (ℝ × ℝ)) := by rw [← h.inter k]; exact ⟨hsub hx, hx'⟩
    rw [mem_singleton_iff] at hx2
    subst hx2
    obtain ⟨s, hs0, hs1, hs⟩ := exists_of_mem_segment hx
    rw [add_sub_cancel_left, smul_smul, ← sub_eq_iff_eq_add', eq_comm, ← sub_eq_zero] at hs
    nth_rw 2 [← one_smul ℝ (v (σ k) - v k)] at hs
    rw [← sub_smul, smul_eq_zero, sub_eq_zero (a := v (σ k))] at hs
    rcases hs with hs | hs
    · nlinarith
    · exact h.ne k hs.symm
  · exact (h.disjoint k j hj.symm hjk hj').mono_left hsub

omit [Fintype ι] in
private theorem IsSimpleCycle.open_notMem (h : IsSimpleCycle σ v) {k j : ι} (hj : j ≠ k) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : v k + t • (v (σ k) - v k) ∉ segment ℝ (v j) (v (σ j)) := by
  intro hm
  by_cases hj' : σ j = k
  · subst hj'
    have h3 : v (σ j) + t • (v (σ (σ j)) - v (σ j)) ∈ ({v (σ j)} : Set (ℝ × ℝ)) := by
      rw [← h.inter j]; exact ⟨hm, add_smul_mem_segment h0.le h1.le⟩
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero, sub_eq_zero] at h3
    exact h3.elim h0.ne' fun h3 => h.ne (σ j) h3.symm
  · exact Set.disjoint_left.1 (h.disjoint_part hj hj' h0.le h1) (right_mem_segment ℝ _ _) hm

omit [Fintype ι] in
private theorem IsSimpleCycle.open_ne (h : IsSimpleCycle σ v) (k j : ι) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : v k + t • (v (σ k) - v k) ≠ v j := by
  intro hm
  by_cases hj : j = k
  · subst hj
    rw [add_eq_left, smul_eq_zero, sub_eq_zero] at hm
    exact hm.elim h0.ne' fun h3 => h.ne j h3.symm
  · exact h.open_notMem hj h0 h1 (hm ▸ left_mem_segment ℝ _ _)

omit [Fintype ι] in
private theorem IsSimpleCycle.injective (h : IsSimpleCycle σ v) : Function.Injective v := by
  intro i j hij
  by_contra hne
  by_cases h3 : σ i = j
  · subst h3; exact h.ne i hij
  by_cases h4 : σ j = i
  · subst h4; exact h.ne j hij.symm
  exact Set.disjoint_left.1 (h.disjoint i j hne h3 h4) (left_mem_segment ℝ _ _)
    (hij ▸ left_mem_segment ℝ _ _)

variable (σ v) in
/-- The turn of the polygon at the vertex `v k`. -/
private noncomputable def turnAt (k : ι) : ℝ := turn (v k - v (σ.symm k)) (v (σ k) - v k)

/-- The winding on the open edge which starts at `v k`. -/
private theorem IsSimpleCycle.winding_open (h : IsSimpleCycle σ v) (k : ι) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    winding σ v (v k + t • (v (σ k) - v k)) = winding σ v (v k) + turnAt σ v k := by
  have hk' : σ.symm k ≠ k := fun h3 => h.one k (by nth_rw 1 [← h3]; simp)
  rw [← sub_eq_iff_eq_add', winding_sub, Finset.sum_eq_single_of_mem (σ.symm k) (Finset.mem_univ _)]
  · rw [Equiv.apply_symm_apply, defect_end_start, add_sub_cancel_left, turn_smul_right h0, turnAt]
  · intro j _ hj
    by_cases hjk : j = k
    · subst hjk
      simpa using defect_line (v j) (v (σ j) - v j) t
    · exact defect_of_disjoint
        (h.disjoint_part hjk (fun h3 => hj (by rw [← h3, Equiv.symm_apply_apply])) h0.le h1)

private theorem IsSimpleCycle.winding_next (h : IsSimpleCycle σ v) (k : ι) :
    winding σ v (v (σ k)) + turnAt σ v (σ k) = winding σ v (v k) + turnAt σ v k := by
  classical
  have h2 := winding_sub (σ := σ) (v := v) (v k) (v (σ k))
  have hk2 : σ.symm k ≠ σ k := fun h3 => h.two k (by rw [← h3]; simp)
  rw [← Finset.sum_subset (Finset.subset_univ {σ.symm k, σ k}), Finset.sum_pair hk2,
    Equiv.apply_symm_apply, defect_end_start, defect_start_end] at h2
  · rw [turnAt, turnAt, Equiv.symm_apply_apply]; linarith
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases hjk : j = k
    · subst hjk
      simpa using defect_line (v j) (v (σ j) - v j) 1
    · exact defect_of_disjoint (h.disjoint k j (Ne.symm hjk) (Ne.symm hj.2)
        fun h3 => hj.1 (by rw [← h3, Equiv.symm_apply_apply]))

/-- The winding plus the turn is the same at all vertices. -/
private theorem IsSimpleCycle.winding_add_turnAt (h : IsSimpleCycle σ v) (k k' : ι) :
    winding σ v (v k) + turnAt σ v k = winding σ v (v k') + turnAt σ v k' := by
  refine h.cyclic {j | winding σ v (v j) + turnAt σ v j = winding σ v (v k') + turnAt σ v k'}
    ⟨k', rfl⟩ (fun j hj => ?_) k
  exact (h.winding_next j).trans hj

/-- Leaving an open edge changes the winding by half a turn, on either side. -/
private theorem winding_beside (k : ι) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x : ℝ × ℝ}
    (hx : ∀ j, j ≠ k →
      Disjoint (segment ℝ (v k + t • (v (σ k) - v k)) x) (segment ℝ (v j) (v (σ j))))
    (hc : cross (v (σ k) - v k) (x - v k) ≠ 0) :
    winding σ v x = winding σ v (v k + t • (v (σ k) - v k)) +
      Real.sign (cross (v (σ k) - v k) (x - v k)) / 2 := by
  have h3 := defect_beside h0 h1 hc
  rw [add_sub_cancel] at h3
  rw [← sub_eq_iff_eq_add', winding_sub, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    fun j _ hj => defect_of_disjoint (hx j hj), h3]

/-! ### The Jordan curve theorem for a simple polygon -/

private theorem continuous_cross (d : ℝ × ℝ) : Continuous fun x => cross d x := by
  unfold cross; fun_prop

/-- A segment `[A, B]` pushed off by small multiples of `bA` and `bB` misses `[C, D]`, if some line
has `[C, D]` on its closed right side, and each of `A` and `B` strictly on its left or on the line
and pushed to the left. -/
private theorem eventually_disjoint {A B C D bA bB d : ℝ × ℝ} {κ : ℝ} (hC : cross d C ≤ κ)
    (hD : cross d D ≤ κ) (hA : κ < cross d A ∨ (cross d A = κ ∧ 0 < cross d bA))
    (hB : κ < cross d B ∨ (cross d B = κ ∧ 0 < cross d bB)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (segment ℝ (A + δ • bA) (B + δ • bB)) (segment ℝ C D) := by
  have key : ∀ X b : ℝ × ℝ, (κ < cross d X ∨ (cross d X = κ ∧ 0 < cross d b)) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), κ < cross d (X + δ • b) := by
    rintro X b (h | ⟨h, h'⟩)
    · have hc : Continuous fun δ : ℝ => cross d (X + δ • b) :=
        (continuous_cross d).comp (by fun_prop)
      have := hc.tendsto 0
      rw [zero_smul, add_zero] at this
      exact (this.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [cross_add_right, cross_smul_right, h]
      linarith [mul_pos (mem_Ioi.1 hδ) h']
  have hconv : ∀ X Y : ℝ × ℝ, ∀ x ∈ segment ℝ X Y, ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧
      cross d x = r * cross d X + s * cross d Y := by
    rintro X Y _ ⟨r, s, hr, hs, hrs, rfl⟩
    exact ⟨r, s, hr, hs, hrs, by rw [cross_add_right, cross_smul_right, cross_smul_right]⟩
  filter_upwards [key A bA hA, key B bB hB] with δ h1 h2
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨r, s, hr, hs, hrs, h3⟩ := hconv _ _ x hx
  obtain ⟨r', s', hr', hs', hrs', h4⟩ := hconv _ _ x hx'
  have h5 : κ < cross d x := by
    rw [h3]
    rcases hr.eq_or_lt with rfl | hr
    · obtain rfl : s = 1 := by linarith
      linarith
    · linarith [mul_lt_mul_of_pos_left h1 hr, mul_le_mul_of_nonneg_left h2.le hs,
        (by rw [← add_mul, hrs, one_mul] : r * κ + s * κ = κ)]
  linarith [mul_le_mul_of_nonneg_left hC hr', mul_le_mul_of_nonneg_left hD hs',
    (by rw [← add_mul, hrs', one_mul] : r' * κ + s' * κ = κ)]

private theorem normSq_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < u.1 * u.1 + u.2 * u.2 := by
  by_contra h
  refine hu (Prod.ext ?_ ?_)
  · simpa using mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2])
  · simpa using mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2])

/-- The multiple of `u` given by the orthogonal projection of a vector parallel to `u`. -/
private theorem eq_smul_of_cross {u w : ℝ × ℝ} (hu : u ≠ 0) (h : cross u w = 0) :
    w = ((u.1 * w.1 + u.2 * w.2) / (u.1 * u.1 + u.2 * u.2)) • u := by
  have h1 := normSq_pos hu
  unfold cross at h
  ext
  · rw [Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1.ne']
    linear_combination -u.2 * h
  · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1.ne']
    linear_combination u.1 * h

/-- Two directions which are not opposite have a common left side. -/
private theorem exists_left {u w : ℝ × ℝ} (hu : u ≠ 0)
    (h : cross u w = 0 → ∃ r : ℝ, 0 < r ∧ w = r • u) :
    ∃ b, 0 < cross u b ∧ 0 < cross w b := by
  rcases lt_trichotomy (cross u w) 0 with h1 | h1 | h1
  · refine ⟨u - w, ?_, ?_⟩
    · rw [cross_sub_right, cross_self]; linarith
    · rw [cross_sub_right, cross_self, cross_swap]; linarith
  · obtain ⟨r, hr, rfl⟩ := h h1
    have h2 : 0 < cross u (-u.2, u.1) := by simp only [cross]; linarith [normSq_pos hu]
    exact ⟨_, h2, by rw [cross_smul_left]; exact mul_pos hr h2⟩
  · refine ⟨w - u, ?_, ?_⟩
    · rw [cross_sub_right, cross_self]; linarith
    · rw [cross_sub_right, cross_self, cross_swap]; linarith

omit [Fintype ι] in
/-- Every vertex has a direction which points to the left of both its edges. -/
private theorem IsSimpleCycle.exists_dirs (h : IsSimpleCycle σ v) :
    ∃ b : ι → ℝ × ℝ,
      ∀ k, 0 < cross (v (σ k) - v k) (b k) ∧ 0 < cross (v (σ k) - v k) (b (σ k)) := by
  have h1 : ∀ k, ∃ b, 0 < cross (v (σ k) - v k) b ∧ 0 < cross (v (σ (σ k)) - v (σ k)) b := by
    intro k
    have hu : v (σ k) - v k ≠ 0 := sub_ne_zero.2 (h.ne k).symm
    refine exists_left hu fun hc => ?_
    obtain ⟨r, hr⟩ : ∃ r : ℝ, v (σ (σ k)) - v (σ k) = r • (v (σ k) - v k) :=
      ⟨_, eq_smul_of_cross hu hc⟩
    refine ⟨r, ?_, hr⟩
    by_contra! hr0
    rcases hr0.eq_or_lt with hr1 | hr1
    · rw [hr1, zero_smul, sub_eq_zero] at hr
      exact h.ne (σ k) hr.symm
    have hinter : ∀ x, x ∈ segment ℝ (v k) (v (σ k)) →
        x ∈ segment ℝ (v (σ k)) (v (σ (σ k))) → x = v (σ k) := fun x h1 h2 => by
      rw [← mem_singleton_iff, ← h.inter k]; exact ⟨h1, h2⟩
    rcases le_total (-r) 1 with hr2 | hr2
    · -- the next vertex lies on the edge `k`
      refine h.ne (σ k) (hinter _ ?_ (right_mem_segment ℝ _ _)).symm
      convert add_smul_mem_segment (a := v k) (b := v (σ k)) (t := 1 + r) (by linarith)
        (by linarith) using 1
      rw [add_smul, one_smul, ← hr]; abel
    · -- the previous vertex lies on the edge `σ k`
      refine h.ne k (hinter _ (left_mem_segment ℝ _ _) ?_)
      convert add_smul_mem_segment (a := v (σ k)) (b := v (σ (σ k))) (t := (-r)⁻¹)
        (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hr2) using 1
      rw [hr, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hr1.ne, neg_one_smul]; abel
  choose b hb using h1
  refine ⟨fun k => b (σ.symm k), fun k => ⟨?_, ?_⟩⟩
  · have := (hb (σ.symm k)).2
    rwa [Equiv.apply_symm_apply] at this
  · beta_reduce; rw [Equiv.symm_apply_apply]; exact (hb k).1

omit [Fintype ι] in
/-- The polygon pushed to one side by a small amount misses the polygon. The vectors `b k` point
to the left of the edges at `v k` if `s = 1`, and to the right if `s = -1`. -/
private theorem IsSimpleCycle.eventually_offset (h : IsSimpleCycle σ v) {b : ι → ℝ × ℝ} {s : ℝ}
    (hb : ∀ k, 0 < s * cross (v (σ k) - v k) (b k) ∧ 0 < s * cross (v (σ k) - v k) (b (σ k)))
    (k j : ι) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (segment ℝ (v k + δ • b k) (v (σ k) + δ • b (σ k)))
      (segment ℝ (v j) (v (σ j))) := by
  have hs : ∀ e x y : ℝ × ℝ, cross (s • e) x = cross (s • e) y + s * cross e (x - y) := by
    intro e x y; rw [cross_smul_left, cross_smul_left, cross_sub_right]; ring
  have hs0 : ∀ i, cross (s • (v (σ i) - v i)) (v (σ i)) = cross (s • (v (σ i) - v i)) (v i) := by
    intro i; rw [hs _ _ (v i), cross_self, mul_zero, add_zero]
  have hb1 : ∀ i, 0 < cross (s • (v (σ i) - v i)) (b i) := fun i => by
    rw [cross_smul_left]; exact (hb i).1
  have hb2 : ∀ i, 0 < cross (s • (v (σ i) - v i)) (b (σ i)) := fun i => by
    rw [cross_smul_left]; exact (hb i).2
  have hs1 : ∀ i, cross (s • (v (σ i) - v i)) (v (σ (σ i))) =
      cross (s • (v (σ i) - v i)) (v i) +
        s * cross (v (σ i) - v i) (v (σ (σ i)) - v (σ i)) := by
    intro i; rw [hs _ _ (v (σ i)), hs0]
  have hs2 : ∀ i, cross (s • (v (σ (σ i)) - v (σ i))) (v i) =
      cross (s • (v (σ (σ i)) - v (σ i))) (v (σ i)) +
        s * cross (v (σ i) - v i) (v (σ (σ i)) - v (σ i)) := by
    intro i
    rw [hs _ _ (v (σ i)), ← neg_sub (v (σ i)) (v i), cross_neg_right,
      cross_swap (v (σ i) - v i), neg_neg]
  by_cases hjk : j = k
  · subst hjk
    exact eventually_disjoint le_rfl (hs0 j).le (Or.inr ⟨rfl, hb1 j⟩) (Or.inr ⟨hs0 j, hb2 j⟩)
  by_cases hjk1 : σ k = j
  · subst hjk1
    rcases le_or_gt (s * cross (v (σ k) - v k) (v (σ (σ k)) - v (σ k))) 0 with hc | hc
    · exact eventually_disjoint (hs0 k).le (by rw [hs1]; linarith) (Or.inr ⟨rfl, hb1 k⟩)
        (Or.inr ⟨hs0 k, hb2 k⟩)
    · exact eventually_disjoint le_rfl (hs0 (σ k)).le (Or.inl (by rw [hs2]; linarith))
        (Or.inr ⟨rfl, hb1 (σ k)⟩)
  by_cases hjk2 : σ j = k
  · subst hjk2
    rcases le_or_gt (s * cross (v (σ j) - v j) (v (σ (σ j)) - v (σ j))) 0 with hc | hc
    · exact eventually_disjoint (by rw [hs2]; linarith) le_rfl (Or.inr ⟨rfl, hb1 (σ j)⟩)
        (Or.inr ⟨hs0 (σ j), hb2 (σ j)⟩)
    · exact eventually_disjoint le_rfl (hs0 j).le (Or.inr ⟨hs0 j, hb2 j⟩)
        (Or.inl (by rw [hs1]; linarith))
  obtain ⟨e, κ, h1, h2, h3, h4⟩ := exists_separating (h.disjoint j k hjk hjk2 hjk1)
  exact eventually_disjoint h1.le h2.le (Or.inl h3) (Or.inl h4)

omit [Fintype ι] in
private theorem isClosed_curve [Finite ι] : IsClosed (curve σ v) :=
  isClosed_iUnion_of_finite fun _ => (isCompact_segment _ _).isClosed

private theorem mem_component_of_segment {S : Set (ℝ × ℝ)} {q x y : ℝ × ℝ}
    (hx : x ∈ connectedComponentIn S q) (h : segment ℝ x y ⊆ S) :
    y ∈ connectedComponentIn S q := by
  rw [connectedComponentIn_eq hx]
  exact (convex_segment x y).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ x y) h (right_mem_segment ℝ x y)

/-- The winding is constant on every component of the complement of the polygon. -/
private theorem winding_eq_of_mem_component {q x : ℝ × ℝ}
    (hx : x ∈ connectedComponentIn (curve σ v)ᶜ q) : winding σ v x = winding σ v q := by
  have hq : q ∈ (curve σ v)ᶜ := by
    by_contra hq
    rw [connectedComponentIn_eq_empty hq] at hx
    exact hx
  refine isPreconnected_connectedComponentIn.induction₂
    (fun x y => winding σ v x = winding σ v y) (fun y hy => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hx
    (mem_connectedComponentIn hq)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_curve.isOpen_compl y
    (connectedComponentIn_subset _ _ hy)
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [Metric.ball_mem_nhds y hε] with z hz
  refine (winding_eq_of_disjoint fun i => Set.disjoint_left.2 fun w hw hw' => ?_).symm
  exact hball ((convex_ball y ε).segment_subset (Metric.mem_ball_self hε) hz hw)
    (mem_iUnion.2 ⟨i, hw'⟩)

omit [Fintype ι] in
/-- The closure of every component of the complement of the polygon meets an open edge. -/
private theorem IsSimpleCycle.exists_mem_closure [Finite ι] (h : IsSimpleCycle σ v) (k₀ : ι)
    {q : ℝ × ℝ} (hq : q ∈ (curve σ v)ᶜ) :
    ∃ k : ι, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      v k + t • (v (σ k) - v k) ∈ closure (connectedComponentIn (curve σ v)ᶜ q) := by
  set C := connectedComponentIn (curve σ v)ᶜ q with hC
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by rw [rank_prod']; norm_num
  have hV : IsPreconnected (range v)ᶜ :=
    ((finite_range v).countable.isPathConnected_compl_of_one_lt_rank
      hrank).isConnected.isPreconnected
  by_contra! hcon
  -- otherwise the component is closed in the complement of the vertices, hence all of it
  have hsub : (range v)ᶜ ⊆ C := by
    refine hV.subset_of_closure_inter_subset isClosed_curve.isOpen_compl.connectedComponentIn
      ⟨q, ?_, mem_connectedComponentIn hq⟩ ?_
    · rintro ⟨i, rfl⟩
      exact hq (mem_iUnion.2 ⟨i, left_mem_segment ℝ _ _⟩)
    rintro p ⟨hp, hpv⟩
    have hpU : p ∈ (curve σ v)ᶜ := by
      intro hpb
      obtain ⟨k, hk⟩ := mem_iUnion.1 hpb
      obtain ⟨t, h0, h1, rfl⟩ := exists_of_mem_segment hk
      exact hcon k t (h0.lt_of_ne' fun ht => hpv ⟨k, by simp [ht]⟩)
        (h1.lt_of_ne fun ht => hpv ⟨σ k, by simp [ht]⟩) hp
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hp _
      isClosed_curve.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hpU)
    rw [hC, connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
    exact mem_connectedComponentIn hpU
  refine connectedComponentIn_subset _ _ (hsub (a := v k₀ + (1 / 2 : ℝ) • (v (σ k₀) - v k₀)) ?_)
    (mem_iUnion.2 ⟨k₀, add_smul_mem_segment (by norm_num) (by norm_num)⟩)
  rintro ⟨j, hj⟩
  exact h.open_ne k₀ j (by norm_num) (by norm_num) hj.symm

/-- Near a point inside a segment, the points on its line are on the segment. -/
private theorem eventually_mem_segment {a e : ℝ × ℝ} (he : e ≠ 0) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    ∀ᶠ x in 𝓝 (a + t • e), cross e (x - a) = 0 → x ∈ segment ℝ a (a + e) := by
  have h2 := normSq_pos he
  have hf : Continuous fun x : ℝ × ℝ =>
      (e.1 * (x - a).1 + e.2 * (x - a).2) / (e.1 * e.1 + e.2 * e.2) := by fun_prop
  have h3 := hf.tendsto (a + t • e)
  have h4 : (e.1 * (a + t • e - a).1 + e.2 * (a + t • e - a).2) / (e.1 * e.1 + e.2 * e.2) = t := by
    rw [div_eq_iff h2.ne', add_sub_cancel_left, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [h4] at h3
  filter_upwards [h3.eventually (Ioo_mem_nhds h0 h1)] with x hx hc
  have h5 := add_smul_mem_segment (a := a) (b := a + e) hx.1.le hx.2.le
  rwa [add_sub_cancel_left, ← eq_smul_of_cross he hc, add_sub_cancel] at h5

/-- Every point off the polygon is joined in the complement to one of the two polygons pushed off
to the left (`s = 1`) or to the right (`s = -1`), and its winding tells which one. -/
private theorem IsSimpleCycle.exists_side (h : IsSimpleCycle σ v) {b : ι → ℝ × ℝ}
    (hb : ∀ k, 0 < cross (v (σ k) - v k) (b k) ∧ 0 < cross (v (σ k) - v k) (b (σ k)))
    {q : ℝ × ℝ} (hq : q ∈ (curve σ v)ᶜ) (k₀ : ι) :
    ∃ s : ℝ, (s = -1 ∨ s = 1) ∧
      winding σ v q = winding σ v (v k₀) + turnAt σ v k₀ + s / 2 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        v k₀ + δ • (s • b k₀) ∈ connectedComponentIn (curve σ v)ᶜ q := by
  obtain ⟨k, t, h0, h1, hp⟩ := h.exists_mem_closure k₀ hq
  set C := connectedComponentIn (curve σ v)ᶜ q with hC
  set e := v (σ k) - v k with he
  set p := v k + t • e with hpdef
  have he0 : e ≠ 0 := sub_ne_zero.2 (h.ne k).symm
  have hve : v k + e = v (σ k) := by rw [he]; abel
  -- a ball around `p` which meets no other edge
  have hev : ∀ᶠ x in 𝓝 p, ∀ j, j ≠ k → x ∉ segment ℝ (v j) (v (σ j)) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = k
    · simp [hj]
    · filter_upwards [(isCompact_segment _ _).isClosed.isOpen_compl.mem_nhds
        (h.open_notMem hj h0 h1)] with x hx _
      exact hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hconv : ∀ {x y : ℝ × ℝ}, x ∈ Metric.ball p ρ → y ∈ Metric.ball p ρ →
      segment ℝ x y ⊆ Metric.ball p ρ := fun hx hy => (convex_ball p ρ).segment_subset hx hy
  -- a point `x` of the component in that ball, off the line of the edge
  obtain ⟨x, hxC, hxb, hxe⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
    (Filter.Eventually.and (Metric.ball_mem_nhds p hρ)
      (eventually_mem_segment (a := v k) he0 h0 h1))).exists
  have hcr : cross e (x - v k) ≠ 0 := fun hc =>
    connectedComponentIn_subset _ _ hxC (mem_iUnion.2 ⟨k, hve ▸ hxe hc⟩)
  set s := Real.sign (cross e (x - v k)) with hsdef
  have hs : s = -1 ∨ s = 1 := Real.sign_apply_eq_of_ne_zero _ hcr
  have hsc : 0 < s * cross e (x - v k) := Real.sign_mul_pos_of_ne_zero _ hcr
  have hsb : ∀ k, 0 < s * cross (v (σ k) - v k) (s • b k) ∧
      0 < s * cross (v (σ k) - v k) (s • b (σ k)) := by
    intro k
    rw [cross_smul_right, cross_smul_right]
    rcases hs with hs | hs <;> rw [hs] <;> simpa using hb k
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← winding_eq_of_mem_component hxC, h.winding_add_turnAt k₀ k, ← h.winding_open k h0 h1]
    refine winding_beside k h0 h1 (fun j hj => Set.disjoint_left.2 fun z hz => ?_) hcr
    exact hball z (hconv (Metric.mem_ball_self hρ) hxb hz) j hj
  -- the polygons pushed off by a small `δ`, and the point of the edge `k` over `p`
  have hoff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j,
      Disjoint (segment ℝ (v i + δ • (s • b i)) (v (σ i) + δ • (s • b (σ i))))
        (segment ℝ (v j) (v (σ j))) := by
    simp_rw [Filter.eventually_all]
    exact fun i j => h.eventually_offset (b := fun i => s • b i) hsb i j
  set bt : ℝ × ℝ := (1 - t) • (s • b k) + t • (s • b (σ k)) with hbt
  have hbtc : 0 < s * cross e bt := by
    rw [hbt, cross_add_right, cross_smul_right (1 - t), cross_smul_right t]
    linarith [mul_pos (sub_pos.2 h1) (hsb k).1, mul_pos h0 (hsb k).2]
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p + δ • bt ∈ Metric.ball p ρ := by
    have hc : Continuous fun δ : ℝ => p + δ • bt := by fun_prop
    have := hc.tendsto 0
    rw [zero_smul, add_zero] at this
    exact (this.eventually (Metric.ball_mem_nhds p hρ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hoff, hnear, self_mem_nhdsWithin] with δ hδ hδb hδ0
  have hsegU : ∀ i, segment ℝ (v i + δ • (s • b i)) (v (σ i) + δ • (s • b (σ i))) ⊆
      (curve σ v)ᶜ := by
    intro i z hz hz'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
    exact Set.disjoint_left.1 (hδ i j) hz hj
  -- from `x` to the point over `p`, on one side of the edge
  have hy : p + δ • bt ∈ C := by
    refine mem_component_of_segment hxC fun z hz hz' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨r, r', hr, hr', hrr, rfl⟩ := hz
      obtain ⟨t', _, _, ht'⟩ := exists_of_mem_segment hj
      have h3 : s * cross e (r • x + r' • (p + δ • bt) - v j) = 0 := by
        rw [ht', add_sub_cancel_left, cross_smul_right, cross_self, mul_zero, mul_zero]
      have h4 : r • x + r' • (p + δ • bt) - v j =
          r • (x - v j) + r' • (t • e + δ • bt) := by
        obtain rfl : r = 1 - r' := by linarith
        rw [hpdef]; module
      rw [h4, cross_add_right, cross_smul_right, cross_smul_right, cross_add_right,
        cross_smul_right, cross_self, cross_smul_right] at h3
      have h5 := mul_pos (mem_Ioi.1 hδ0) hbtc
      rcases hr'.eq_or_lt with h6 | h6
      · obtain rfl : r = 1 := by linarith
        rw [← h6] at h3; linarith
      · linarith [mul_nonneg hr hsc.le, mul_pos h6 h5]
    · exact hball z (hconv hxb hδb hz) j hjk hj
  -- then along the polygon pushed off
  refine h.cyclic {j | v j + δ • (s • b j) ∈ C} ⟨k, mem_component_of_segment hy ?_⟩
    (fun j hj => mem_component_of_segment hj (hsegU j)) k₀
  refine Subset.trans ((convex_segment _ _).segment_subset ?_ (left_mem_segment ℝ _ _)) (hsegU k)
  convert add_smul_mem_segment (a := v k + δ • (s • b k)) (b := v (σ k) + δ • (s • b (σ k)))
    h0.le h1.le using 1
  rw [hpdef, hbt, he]; module

omit [Fintype ι] in
private theorem norm_le_of_mem_curve {R : ℝ} (hR : ∀ i, ‖v i‖ ≤ R) {x : ℝ × ℝ}
    (hx : x ∈ curve σ v) : ‖x‖ ≤ R := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_closedBall_zero_iff.1 <| (convex_closedBall (0 : ℝ × ℝ) R).segment_subset
    (mem_closedBall_zero_iff.2 (hR i)) (mem_closedBall_zero_iff.2 (hR (σ i))) hi

/-- The Jordan curve theorem for a simple polygon: off the polygon, the winding is one nonzero
constant `τ` where the component of the complement is bounded, and `0` elsewhere. Moreover, the
winding plus the turn at a vertex is `τ / 2`. -/
private theorem IsSimpleCycle.classify (h : IsSimpleCycle σ v) (k₀ : ι) :
    ∃ τ : ℝ, τ ≠ 0 ∧ (∀ k, winding σ v (v k) + turnAt σ v k = τ / 2) ∧
      ∀ q ∈ (curve σ v)ᶜ,
        (Bornology.IsBounded (connectedComponentIn (curve σ v)ᶜ q) ∧ winding σ v q = τ) ∨
        (¬Bornology.IsBounded (connectedComponentIn (curve σ v)ᶜ q) ∧ winding σ v q = 0) := by
  obtain ⟨b, hb⟩ := h.exists_dirs
  obtain ⟨R, hR⟩ := exists_norm_le v
  have hbdd : ∀ q, winding σ v q ≠ 0 →
      Bornology.IsBounded (connectedComponentIn (curve σ v)ᶜ q) := by
    refine fun q hW => (Metric.isBounded_closedBall (x := 0) (r := R)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    by_contra! hx'
    exact hW ((winding_eq_of_mem_component hx).symm.trans (winding_far hR hx'))
  -- the points of a horizontal ray far away
  have hnorm : ∀ r : ℝ, r ≤ ‖((r, 0) : ℝ × ℝ)‖ := fun r =>
    (le_abs_self r).trans (norm_fst_le ((r, 0) : ℝ × ℝ))
  have hray : ∀ r : ℝ, R + 1 ≤ r → ((r, 0) : ℝ × ℝ) ∈ (curve σ v)ᶜ := fun r hr hm => by
    linarith [norm_le_of_mem_curve hR hm, hnorm r]
  set z : ℝ × ℝ := (R + 1, 0) with hz
  have hzub : ¬Bornology.IsBounded (connectedComponentIn (curve σ v)ᶜ z) := by
    intro hB
    have hpre : IsPreconnected ((fun r : ℝ => ((r, 0) : ℝ × ℝ)) '' Ici (R + 1)) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hsub := hpre.subset_connectedComponentIn (x := z) (F := (curve σ v)ᶜ)
      ⟨R + 1, self_mem_Ici, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hray r hr)
    obtain ⟨M, hM⟩ := (hB.subset hsub).exists_norm_le
    have h1 := hM _ ⟨max (R + 1) (M + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    linarith [hnorm (max (R + 1) (M + 1)), le_max_right (R + 1) (M + 1)]
  obtain ⟨s, hs, hsW, hsC⟩ := h.exists_side hb (hray _ le_rfl) k₀
  rw [winding_far hR ((lt_add_one R).trans_le (hnorm _))] at hsW
  refine ⟨-s, ?_, fun k => by rw [h.winding_add_turnAt k k₀]; linarith, fun q hq => ?_⟩
  · rcases hs with rfl | rfl <;> norm_num
  obtain ⟨s', hs', hsW', hsC'⟩ := h.exists_side hb hq k₀
  by_cases hss : s' = s
  · -- the same side as the ray
    subst hss
    obtain ⟨δ, hδ1, hδ2⟩ := (hsC.and hsC').exists
    refine Or.inr ⟨?_, by rw [hsW', ← hsW]⟩
    rwa [connectedComponentIn_eq hδ2, ← connectedComponentIn_eq hδ1]
  · have h3 : s' = -s := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all
    have h4 : winding σ v q = -s := by rw [hsW', h3]; linarith
    refine Or.inl ⟨hbdd q ?_, h4⟩
    rcases hs with rfl | rfl <;> rw [h4] <;> norm_num

end Winding

/-! ### The total turning of a simple polygon -/

/-- A sum over the pairs `i < j < n` in which only neighbours, and the first with the last index,
contribute. -/
private theorem sum_pairs (D : ℕ → ℕ → ℝ) (k : ℕ)
    (h : ∀ i j, i + 1 < j → j < k + 3 → ¬(i = 0 ∧ j = k + 2) → D i j = 0) :
    ∑ j ∈ Finset.range (k + 3), ∑ i ∈ Finset.range j, D i j =
      D 0 (k + 2) + ∑ j ∈ Finset.range (k + 2), D j (j + 1) := by
  have h1 : ∑ i ∈ Finset.range (k + 2), D i (k + 2) = D (k + 1) (k + 2) + D 0 (k + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, add_comm]
    intro i hi
    rw [Finset.mem_range] at hi
    exact h (i + 1) (k + 2) (by omega) (by omega) (by omega)
  have h2 : ∑ j ∈ Finset.range (k + 2), ∑ i ∈ Finset.range j, D i j =
      ∑ j ∈ Finset.range (k + 1), D j (j + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [Finset.mem_range] at hi
    exact h i (j + 1) (by omega) (by omega) (by omega)
  rw [Finset.sum_range_succ, h1, h2, Finset.sum_range_succ _ (k + 1)]
  ring

/-- A polygonal form of Hopf's theorem on the turning of tangents. The turns at the vertices of a
closed polygon whose non-adjacent edges are disjoint add up to twice the sum of the winding around
the first vertex and the turn there. -/
private theorem turning_identity {n : ℕ} (hn : 3 ≤ n) (V : ℕ → ℝ × ℝ) (h0 : V n = V 0)
    (h1 : V (n + 1) = V 1)
    (hd : ∀ i j, i + 1 < j → j < n → ¬(i = 0 ∧ j + 1 = n) →
      Disjoint (segment ℝ (V i) (V (i + 1))) (segment ℝ (V j) (V (j + 1)))) :
    ∑ j ∈ Finset.range n, turn (V (j + 1) - V j) (V (j + 2) - V (j + 1)) =
      2 * (∑ j ∈ Finset.range n, turn (V j - V 0) (V (j + 1) - V 0) +
        turn (V n - V (n - 1)) (V 1 - V 0)) := by
  -- the turn of the edge `j` seen from the vertex `i`
  set a : ℕ → ℕ → ℝ := fun i j => turn (V j - V i) (V (j + 1) - V i) with ha
  have ha0 : ∀ i, a i i = 0 := fun i => by simp [ha, turn_zero_left]
  have ha1 : ∀ i, a (i + 1) i = 0 := fun i => by simp [ha, turn_zero_right]
  have han : ∀ i, a n i = a 0 i := fun i => by simp [ha, h0]
  -- `turn_quad` for the edges `i` and `j`, summed over the pairs `i < j` in two ways
  set D : ℕ → ℕ → ℝ := fun i j => (a (i + 1) j - a i j) - (a (j + 1) i - a j i) with hD
  have hflip : ∀ x y z : ℝ × ℝ, turn (x - z) (y - z) = turn (z - x) (z - y) := fun x y z => by
    rw [← turn_neg_neg, neg_sub, neg_sub]
  have hDdisj : ∀ i j, i + 1 < j → j < n → ¬(i = 0 ∧ j + 1 = n) → D i j = 0 := by
    intro i j h2 h3 h4
    simp only [hD, ha]
    rw [turn_quad (hd i j h2 h3 h4), sub_self]
  have hDadj : ∀ i, D i (i + 1) = -turn (V (i + 1) - V i) (V (i + 2) - V (i + 1)) := by
    intro i
    simp only [hD, ha0, ha1]
    simp only [ha]
    rw [hflip (V i), ← turn_add_turn (V (i + 1) - V i) (V (i + 2) - V (i + 1)),
      show V (i + 1) - V i + (V (i + 2) - V (i + 1)) = V (i + 2) - V i by abel]
    ring
  have hDlast : D 0 (n - 1) = turn (V n - V (n - 1)) (V 1 - V 0) := by
    have h6 : n - 1 + 1 = n := by omega
    simp only [hD]
    rw [h6, han, ha0]
    simp only [ha, zero_add]
    rw [h6, h0, sub_self, turn_zero_right, ← turn_add_turn (V 0 - V (n - 1)) (V 1 - V 0),
      show V 0 - V (n - 1) + (V 1 - V 0) = V 1 - V (n - 1) by abel, hflip (V (n - 1))]
    ring
  have hS : ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, D i j =
      -(2 * ∑ j ∈ Finset.range n, a 0 j) := by
    have hE : ∀ m, ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, (a (j + 1) i - a j i) =
        ∑ i ∈ Finset.range m, a m i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ha1, Finset.sum_sub_distrib]; ring
    have hF : ∀ j, ∑ i ∈ Finset.range j, (a (i + 1) j - a i j) = -a 0 j := by
      intro j; rw [Finset.sum_range_sub (fun i => a i j) j, ha0, zero_sub]
    simp only [hD]
    simp_rw [Finset.sum_sub_distrib (f := fun i => a (i + 1) _ - a i _), hF]
    rw [Finset.sum_sub_distrib, hE, Finset.sum_neg_distrib]
    simp_rw [han]
    ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [sum_pairs D k fun i j h2 h3 h4 => hDdisj i j h2 h3 (by omega)] at hS
  rw [show k + 3 - 1 = k + 2 by omega] at hDlast ⊢
  rw [hDlast, Finset.sum_congr rfl fun j _ => hDadj j, Finset.sum_neg_distrib] at hS
  rw [h0] at hS
  simp only [ha] at hS
  rw [Finset.sum_range_succ, show V (k + 2 + 2) = V 1 from h1, show V (k + 2 + 1) = V 0 from h0]
  linarith

/-! ### The integral and the lattice sum of the winding -/

/-- A real function of lattice triangles which is alternating, additive under subdivision and
invariant under translations and under `x ↦ -x` is a multiple of the determinant. -/
private theorem cocycle_eq_det (Φ : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hcyc : ∀ a b c, Φ b c a = Φ a b c) (hswap : ∀ a b c, Φ b a c = -Φ a b c)
    (hadd : ∀ a b c d, Φ a b c + Φ a c d = Φ a b d + Φ b c d)
    (htrans : ∀ a b c t, Φ (a + t) (b + t) (c + t) = Φ a b c)
    (hneg : ∀ a b c, Φ (-a) (-b) (-c) = Φ a b c) (u w : ℤ × ℤ) :
    Φ 0 u w = ((u.1 * w.2 - u.2 * w.1 : ℤ) : ℝ) * Φ 0 (1, 0) (0, 1) := by
  have hanti : ∀ u w, Φ 0 w u = -Φ 0 u w := fun u w => by rw [← hswap 0 u w, hcyc u 0 w]
  have hrefl : ∀ a b c t, Φ (t - a) (t - b) (t - c) = Φ a b c := by
    intro a b c t
    rw [← hneg a b c, ← htrans (-a) (-b) (-c) t]
    simp only [sub_eq_neg_add]
  -- the two ways to cut a parallelogram into two triangles
  have hpar : ∀ u w, Φ 0 u (u + w) = Φ 0 u w := by
    intro u w
    have e1 := hadd 0 u (u + w) w
    have e2 := hrefl 0 (u + w) w (u + w)
    have e3 := hrefl u (u + w) w (u + w)
    simp only [sub_zero, sub_self, add_sub_cancel_left, add_sub_cancel_right] at e2 e3
    rw [← e2, ← e3, ← hcyc (u + w) 0 u, ← hcyc w 0 u] at e1
    linarith
  have hcoc : ∀ u v w, Φ 0 v w = Φ 0 u v + Φ 0 (u + v) w - Φ 0 u (v + w) := by
    intro u v w
    have e1 := hadd 0 u (u + v) (u + v + w)
    have e2 := htrans 0 v (v + w) u
    rw [zero_add, add_comm v u, show v + w + u = u + v + w by abel] at e2
    have e3 := hpar u (v + w)
    rw [← add_assoc] at e3
    linarith [hpar u v, hpar (u + v) w, hpar v w]
  have hlin : ∀ u v w, Φ 0 (u + v) w = Φ 0 u w + Φ 0 v w := by
    have key : ∀ u v w, Φ 0 (u + v) w - Φ 0 u w - Φ 0 v w =
        -(Φ 0 (v + w) u - Φ 0 v u - Φ 0 w u) := fun u v w => by
      linarith [hcoc u v w, hanti u (v + w), hanti u v, hanti u w]
    intro u v w
    linarith [key u v w, key v w u, key w u v]
  have hself : ∀ u, Φ 0 u u = 0 := fun u => by linarith [hanti u u]
  have hbasis : ∀ u w : ℤ × ℤ, Φ 0 u w = u.1 * Φ 0 (1, 0) w + u.2 * Φ 0 (0, 1) w := by
    intro u w
    let G : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' (fun u => Φ 0 u w) fun u v => hlin u v w
    have e1 : G u = G (u.1 • ((1 : ℤ), (0 : ℤ)) + u.2 • ((0 : ℤ), (1 : ℤ))) := by
      congr 1; ext <;> simp
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at e1
    exact e1
  rw [hbasis u w, hanti w (1, 0), hanti w (0, 1), hbasis w (1, 0), hbasis w (0, 1), hself, hself,
    hanti (1, 0) (0, 1)]
  push_cast
  ring

/-- The winding of the closed triangle `a b c` around `x`. -/
private noncomputable def triangleWinding (a b c x : ℝ × ℝ) : ℝ :=
  turn (a - x) (b - x) + turn (b - x) (c - x) + turn (c - x) (a - x)

private theorem triangleWinding_eq (a b c : ℝ × ℝ) :
    triangleWinding a b c = winding (finRotate 3) ![a, b, c] := by
  ext x; simp [triangleWinding, winding, Fin.sum_univ_three]

private theorem winding_eq_sum_triangleWinding {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (v : ι → ℝ × ℝ) (x : ℝ × ℝ) :
    winding σ v x = ∑ i, triangleWinding 0 (v i) (v (σ i)) x := by
  have h : ∑ i, (turn (0 - x) (v i - x) - turn (0 - x) (v (σ i) - x)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => turn (0 - x) (v i - x)), sub_self]
  unfold winding triangleWinding
  rw [← add_zero (∑ i, turn (v i - x) (v (σ i) - x)), ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [turn_swap (0 - x) (v (σ i) - x)]; ring

/-- The profile of the winding of the unit square: `1` on `(0, 1)`, `1 / 2` at `0` and at `1`, and
`0` elsewhere. -/
private noncomputable def unitProfile (x : ℝ) : ℝ := (Real.sign x + Real.sign (1 - x)) / 2

private theorem unitProfile_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : unitProfile x = 1 := by
  rw [unitProfile, Real.sign_of_pos h0, Real.sign_of_pos (by linarith)]; norm_num

private theorem unitProfile_zero : unitProfile 0 = 1 / 2 := by simp [unitProfile]

private theorem unitProfile_one : unitProfile 1 = 1 / 2 := by simp [unitProfile]

private theorem unitProfile_of_notMem {x : ℝ} (h : x < 0 ∨ 1 < x) : unitProfile x = 0 := by
  rcases h with h | h
  · rw [unitProfile, Real.sign_of_neg h, Real.sign_of_pos (by linarith)]; norm_num
  · rw [unitProfile, Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]; norm_num

private theorem unitProfile_nonneg (x : ℝ) : 0 ≤ unitProfile x := by
  by_cases h : x < 0 ∨ 1 < x
  · rw [unitProfile_of_notMem h]
  push Not at h
  rcases h.1.eq_or_lt with rfl | h0
  · rw [unitProfile_zero]; norm_num
  rcases h.2.eq_or_lt with rfl | h1
  · rw [unitProfile_one]; norm_num
  · rw [unitProfile_of_mem h0 h1]; norm_num

/-- The unit square, cut into two triangles. -/
private theorem triangleWinding_square (x : ℝ × ℝ) :
    triangleWinding 0 (1, 0) (1, 1) x + triangleWinding 0 (1, 1) (0, 1) x =
      unitProfile x.1 * unitProfile x.2 := by
  have h1 := unitProfile_nonneg x.2
  rw [unitProfile] at h1
  have h2 : Real.sign (0 - x.2) = -Real.sign x.2 := by rw [zero_sub, Real.sign_neg]
  unfold triangleWinding
  rw [turn_swap ((0 : ℝ × ℝ) - x) ((1, 1) - x)]
  simp only [turn, cross, unitProfile, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
    sub_self, abs_zero, zero_mul, zero_div, zero_add]
  rw [show (1 - x.1) * (1 - x.2) - (0 - x.2) * (1 - x.1) = 1 - x.1 by ring,
    show (0 - x.1) * (0 - x.2) - (1 - x.2) * (0 - x.1) = x.1 by ring, h2,
    show -Real.sign x.2 - Real.sign (1 - x.2) = -(Real.sign x.2 + Real.sign (1 - x.2)) by ring,
    show Real.sign (1 - x.2) - -Real.sign x.2 = Real.sign x.2 + Real.sign (1 - x.2) by ring,
    abs_neg, abs_of_nonneg (by linarith)]
  ring

private theorem toPlane_zero : toPlane 0 = 0 := by simp [toPlane]

private theorem toPlane_add (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  simp [toPlane]

private theorem toPlane_neg (a : ℤ × ℤ) : toPlane (-a) = -toPlane a := by simp [toPlane]

private theorem toPlane_injective : Function.Injective toPlane := fun a b h => by
  simpa [toPlane, Prod.ext_iff] using h

/-- A functional which is additive on triangle windings, odd, invariant under lattice translations
and `x ↦ -x`, and `1` on the winding of the unit square, is half the determinant on the winding of
a lattice triangle. -/
private theorem functional_triangleWinding (L : (ℝ × ℝ → ℝ) → ℝ)
    (hadd : ∀ a b c a' b' c', L (fun x => triangleWinding a b c x + triangleWinding a' b' c' x) =
      L (triangleWinding a b c) + L (triangleWinding a' b' c'))
    (hodd : ∀ f : ℝ × ℝ → ℝ, L (fun x => -f x) = -L f)
    (htrans : ∀ (f : ℝ × ℝ → ℝ) (t : ℤ × ℤ), L (fun x => f (x + toPlane t)) = L f)
    (hneg : ∀ f : ℝ × ℝ → ℝ, L (fun x => f (-x)) = L f)
    (hsquare : L (fun x => unitProfile x.1 * unitProfile x.2) = 1) (u w : ℤ × ℤ) :
    L (triangleWinding 0 (toPlane u) (toPlane w)) =
      ((u.1 * w.2 - u.2 * w.1 : ℤ) : ℝ) / 2 := by
  have key := cocycle_eq_det
    (fun a b c => L (triangleWinding (toPlane a) (toPlane b) (toPlane c))) ?_ ?_ ?_ ?_ ?_
  · simp only [toPlane_zero] at key
    have h1 := hsquare
    simp_rw [← triangleWinding_square] at h1
    rw [hadd, show ((1, 0) : ℝ × ℝ) = toPlane (1, 0) by simp [toPlane],
      show ((1, 1) : ℝ × ℝ) = toPlane (1, 1) by simp [toPlane],
      show ((0, 1) : ℝ × ℝ) = toPlane (0, 1) by simp [toPlane], key (1, 0) (1, 1),
      key (1, 1) (0, 1)] at h1
    push_cast at h1
    rw [key u w, div_eq_mul_one_div]
    congr 1
    linarith
  · intro a b c; congr 1; ext x; unfold triangleWinding; ring
  · intro a b c
    rw [← hodd]; congr 1; ext x; unfold triangleWinding
    rw [turn_swap (toPlane a - x) (toPlane b - x), turn_swap (toPlane c - x) (toPlane a - x),
      turn_swap (toPlane b - x) (toPlane c - x)]
    ring
  · intro a b c d
    rw [← hadd, ← hadd]; congr 1; ext x; unfold triangleWinding
    rw [turn_swap (toPlane a - x) (toPlane c - x), turn_swap (toPlane b - x) (toPlane d - x)]
    ring
  · intro a b c t
    rw [← htrans _ t]; congr 1; ext x
    simp only [triangleWinding, toPlane_add, add_sub_add_right_eq_sub]
  · intro a b c
    rw [← hneg]; congr 1; ext x
    simp only [triangleWinding, toPlane_neg, neg_sub_neg]
    rw [← turn_neg_neg (x - toPlane a), ← turn_neg_neg (x - toPlane b),
      ← turn_neg_neg (x - toPlane c)]
    simp only [neg_sub]

private theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private theorem abs_turn_le (u w : ℝ × ℝ) : |turn u w| ≤ 1 := by
  have h1 : |Real.sign u.2 - Real.sign w.2| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [abs_sign_le u.2, abs_sign_le w.2])
  rw [turn, abs_div, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_one (by norm_num)]
  nlinarith [abs_sign_le (cross u w), abs_nonneg (Real.sign u.2 - Real.sign w.2),
    abs_nonneg (Real.sign (cross u w))]

private theorem isAddHaarMeasure_volume : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure

attribute [local instance] isAddHaarMeasure_volume

section Sums

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)

private theorem measurable_winding (v : ι → ℝ × ℝ) : Measurable (winding σ v) := by
  unfold winding turn cross
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun q : ℝ × ℝ => Real.sign (v i - q).2 := measurable_sign.comp (by fun_prop)
  have h2 : Measurable fun q : ℝ × ℝ => Real.sign (v (σ i) - q).2 :=
    measurable_sign.comp (by fun_prop)
  have h3 : Measurable fun q : ℝ × ℝ => Real.sign ((v i - q).1 * (v (σ i) - q).2 -
      (v i - q).2 * (v (σ i) - q).1) := measurable_sign.comp (by fun_prop)
  exact ((h1.sub h2).abs.mul h3).div_const 4

private theorem integrable_winding (v : ι → ℝ × ℝ) : Integrable (winding σ v) := by
  obtain ⟨R, hR⟩ := exists_norm_le v
  have h1 : IntegrableOn (winding σ v) (Metric.closedBall 0 R) := by
    refine Measure.integrableOn_of_bounded (M := Fintype.card ι)
      (isCompact_closedBall _ _).measure_lt_top.ne (measurable_winding σ v).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_turn_le _ _).trans ?_
    simp
  rwa [integrableOn_iff_integrable_of_support_subset] at h1
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! hx'
  exact hx (winding_far hR hx')

private theorem finite_lattice_ball (R : ℝ) : {z : ℤ × ℤ | ‖toPlane z‖ ≤ R}.Finite := by
  refine (finite_Icc ((-⌈R⌉, -⌈R⌉) : ℤ × ℤ) (⌈R⌉, ⌈R⌉)).subset fun z hz => ?_
  have h1 := abs_le.1 ((norm_fst_le (toPlane z)).trans hz)
  have h2 := abs_le.1 ((norm_snd_le (toPlane z)).trans hz)
  have h3 := Int.le_ceil R
  simp only [toPlane] at h1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> rify <;> linarith

private theorem finite_support_winding (v : ι → ℝ × ℝ) :
    (Function.support fun z : ℤ × ℤ => winding σ v (toPlane z)).Finite := by
  obtain ⟨R, hR⟩ := exists_norm_le v
  refine (finite_lattice_ball R).subset fun z hz => ?_
  by_contra hx'
  exact hz (winding_far hR (not_le.1 hx'))

private theorem integral_triangleWinding (u w : ℤ × ℤ) :
    ∫ x, triangleWinding 0 (toPlane u) (toPlane w) x =
      ((u.1 * w.2 - u.2 * w.1 : ℤ) : ℝ) / 2 := by
  have hint : ∀ a b c, Integrable (triangleWinding a b c) := fun a b c => by
    rw [triangleWinding_eq]; exact integrable_winding _ _
  refine functional_triangleWinding (fun f => ∫ x, f x)
    (fun a b c a' b' c' => integral_add (hint a b c) (hint a' b' c')) (fun f => integral_neg f)
    (fun f t => integral_add_right_eq_self f _) (fun f => integral_neg_eq_self f _) ?_ u w
  have h1 : unitProfile =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator fun _ => 1 := by
    have h2 : ∀ y : ℝ, ∀ᵐ x : ℝ, x ≠ y := fun y => by simp [ae_iff]
    filter_upwards [h2 0, h2 1] with x hx0 hx1
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, unitProfile_of_mem hx.1 hx.2]
    · rw [indicator_of_notMem hx, unitProfile_of_notMem]
      by_contra! hcon
      exact hx ⟨hcon.1.lt_of_ne' hx0, hcon.2.lt_of_ne hx1⟩
  have h3 : ∫ x, unitProfile x = 1 := by
    rw [integral_congr_ae h1, integral_indicator_const _ measurableSet_Ioo]; simp
  rw [Measure.volume_eq_prod, integral_prod_mul, h3, one_mul]

private theorem finsum_triangleWinding (u w : ℤ × ℤ) :
    ∑ᶠ z, triangleWinding 0 (toPlane u) (toPlane w) (toPlane z) =
      ((u.1 * w.2 - u.2 * w.1 : ℤ) : ℝ) / 2 := by
  have hfin : ∀ a b c,
      (Function.support fun z : ℤ × ℤ => triangleWinding a b c (toPlane z)).Finite :=
    fun a b c => by rw [triangleWinding_eq]; exact finite_support_winding _ _
  refine functional_triangleWinding (fun f => ∑ᶠ z, f (toPlane z))
    (fun a b c a' b' c' => finsum_add_distrib (hfin a b c) (hfin a' b' c'))
    (fun f => finsum_neg_distrib _) (fun f t => ?_) (fun f => ?_) ?_ u w
  · simp only [← toPlane_add]
    exact finsum_comp_equiv (Equiv.addRight t) (f := fun z => f (toPlane z))
  · simp only [← toPlane_neg]
    exact finsum_comp_equiv (Equiv.neg (ℤ × ℤ)) (f := fun z => f (toPlane z))
  · have h1 : ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) → unitProfile n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      refine unitProfile_of_notMem ?_
      norm_cast
      omega
    rw [finsum_eq_sum_of_support_subset (s := ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ))]
    · simp only [toPlane]
      rw [Finset.sum_product]
      norm_num [unitProfile_zero, unitProfile_one]
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_product]
      simp only [Function.mem_support, toPlane, ne_eq, mul_eq_zero, not_or] at hz
      exact ⟨by_contra fun h => hz.1 (h1 _ h), by_contra fun h => hz.2 (h1 _ h)⟩

/-- For a closed lattice polygon, the integral of the winding over the plane equals its sum over
the lattice. -/
private theorem integral_winding_eq_finsum (v : ι → ℤ × ℤ) :
    ∫ x, winding σ (fun i => toPlane (v i)) x =
      ∑ᶠ z, winding σ (fun i => toPlane (v i)) (toPlane z) := by
  simp_rw [winding_eq_sum_triangleWinding]
  rw [integral_finsetSum _ fun i _ => by rw [triangleWinding_eq]; exact integrable_winding _ _,
    finsum_sum_comm _ _ fun i _ => by rw [triangleWinding_eq]; exact finite_support_winding _ _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_triangleWinding, finsum_triangleWinding]

end Sums

/-! ### The polygon of the statement -/

private theorem val_finRotate {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = (i + 1) % n := by
  simpa using Fin.coe_finRotate_pow 1 i

private theorem isSimpleCycle_of_isSimple {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℤ × ℤ}
    (h : IsSimple (latPoly v)) : IsSimpleCycle (finRotate n) fun i => toPlane (v i) where
  ne := h.1
  disjoint i j hij h1 h2 := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment, latPoly]
      using h.2.1 i j hij fun h3 => h3.elim h1 h2
  inter i := by simpa only [Polygon.edgeSet, affineSegment_eq_segment, latPoly] using h.2.2 i
  one i h1 := by
    have h2 := congrArg Fin.val h1
    rw [val_finRotate] at h2
    rcases Nat.lt_or_ge (i + 1) n with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h2; omega
    · rw [show (i : ℕ) + 1 = n by omega, Nat.mod_self] at h2; omega
  two i h1 := by
    have h2 := congrArg Fin.val h1
    rw [val_finRotate, val_finRotate, Nat.mod_add_mod] at h2
    rcases Nat.lt_or_ge (i + 1 + 1) n with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h2; omega
    · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h2; omega
  cyclic S hS hS2 i := by
    obtain ⟨k, hk⟩ := hS
    have h1 : ∀ j : ℕ, (finRotate n ^ j) k ∈ S := by
      intro j
      induction j with
      | zero => simpa using hk
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS2 _ ih
    have h2 : (finRotate n ^ (i + n - k : ℕ)) k = i := by
      ext
      rw [Fin.coe_finRotate_pow, show (k : ℕ) + (i + n - k) = i + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    exact h2 ▸ h1 _

private theorem boundary_eq_curve {n : ℕ} (v : Fin n → ℤ × ℤ) :
    (latPoly v).boundary (R := ℝ) = curve (finRotate n) fun i => toPlane (v i) := by
  simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment, curve, latPoly]

/-- The turns of a simple polygon add up to `τ`, if the winding plus the turn at a vertex is
`τ / 2`. -/
private theorem IsSimpleCycle.sum_turnAt {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ × ℝ}
    (h : IsSimpleCycle (finRotate n) v) {τ : ℝ}
    (hτ : ∀ k, winding (finRotate n) v (v k) + turnAt (finRotate n) v k = τ / 2) :
    ∑ k, turnAt (finRotate n) v k = τ := by
  have hn0 : 0 < n := by omega
  set V : ℕ → ℝ × ℝ := fun k => v ⟨k % n, Nat.mod_lt _ hn0⟩ with hV
  have hV0 : ∀ i : Fin n, V i = v i := fun i =>
    congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have hV1 : ∀ i : Fin n, V (i + 1) = v (finRotate n i) := fun i =>
    congrArg v (Fin.ext (val_finRotate i).symm)
  have hV2 : ∀ i : Fin n, V (i + 2) = v (finRotate n (finRotate n i)) := fun i =>
    congrArg v (Fin.ext (by rw [val_finRotate, val_finRotate, Nat.mod_add_mod]))
  have hVn : ∀ k, V (k + n) = V k := fun k =>
    congrArg v (Fin.ext (Nat.add_mod_right k n))
  have key := turning_identity hn V (by simpa using hVn 0) (by simpa [add_comm] using hVn 1) ?_
  · rw [Finset.sum_range, Finset.sum_range] at key
    simp_rw [hV0, hV1, hV2] at key
    set z : Fin n := ⟨0, hn0⟩ with hz
    have hlast : V (n - 1) = v ((finRotate n).symm z) := by
      have h2 := hV0 ((finRotate n).symm z)
      have h3 := val_finRotate ((finRotate n).symm z)
      rw [Equiv.apply_symm_apply] at h3
      have h4 := ((finRotate n).symm z).isLt
      rcases Nat.lt_or_ge ((((finRotate n).symm z : Fin n) : ℕ) + 1) n with h5 | h5
      · rw [Nat.mod_eq_of_lt h5] at h3; simp [hz] at h3
      · rw [← h2]; congr 1; omega
    rw [hlast, show V n = V 0 by simpa using hVn 0, show V 0 = v z from hV0 z,
      show V 1 = v (finRotate n z) from hV1 z] at key
    have h6 := hτ z
    unfold winding turnAt at h6
    rw [h6] at key
    rw [← Equiv.sum_comp (finRotate n)]
    simp_rw [turnAt, Equiv.symm_apply_apply]
    linarith
  · intro i j h1 h2 h3
    have e1 := hV0 ⟨i, by omega⟩
    have e2 := hV0 ⟨j, h2⟩
    have e3 := hV1 ⟨i, by omega⟩
    have e4 := hV1 ⟨j, h2⟩
    dsimp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    refine h.disjoint _ _ (by simp [Fin.ext_iff]; omega) ?_ ?_ <;>
      rw [ne_eq, Fin.ext_iff, val_finRotate] <;> dsimp only
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rcases Nat.lt_or_ge (j + 1) n with h5 | h5
      · rw [Nat.mod_eq_of_lt h5]; omega
      · rw [show j + 1 = n by omega, Nat.mod_self]; omega

private theorem volume_segment (a b : ℝ × ℝ) : volume (segment ℝ a b) = 0 := by
  rw [← affineSegment_eq_segment]
  refine measure_mono_null (affineSegment_subset_affineSpan ℝ a b)
    (Measure.addHaar_affineSubspace _ _ fun h => ?_)
  have h1 : Module.finrank ℝ (vectorSpan ℝ ({a, b} : Set (ℝ × ℝ))) ≤ 1 :=
    (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    Module.finrank_prod, Module.finrank_self] at h1
  omega

section Assembly

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {τ : ℝ}

/-- The integral of the winding is `τ` times the enclosed area. -/
private theorem integral_winding_eq_area {v : ι → ℝ × ℝ}
    (hin : ∀ q ∈ inside (curve σ v), winding σ v q = τ)
    (hout : ∀ q ∈ (curve σ v)ᶜ, q ∉ inside (curve σ v) → winding σ v q = 0) :
    ∫ x, winding σ v x = τ * area (curve σ v) := by
  have hmeas : MeasurableSet (inside (curve σ v)) :=
    (Set.isOpen_inside isClosed_curve).measurableSet
  have hnull : volume (curve σ v) = 0 := measure_iUnion_null fun i => volume_segment _ _
  have h1 : winding σ v =ᵐ[volume] (inside (curve σ v)).indicator fun _ => τ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with q hq
    by_cases hq' : q ∈ inside (curve σ v)
    · rw [indicator_of_mem hq', hin q hq']
    · rw [indicator_of_notMem hq', hout q hq hq']
  rw [integral_congr_ae h1, integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]; rfl

/-- The lattice sum of the winding of a simple lattice polygon with `I` lattice points inside and
`B` on the boundary is `τ I + (τ / 2) B` minus the total turning. -/
private theorem finsum_winding {v : ι → ℤ × ℤ}
    (h : IsSimpleCycle σ fun i => toPlane (v i))
    (hin : ∀ q ∈ inside (curve σ fun i => toPlane (v i)),
      winding σ (fun i => toPlane (v i)) q = τ)
    (hout : ∀ q ∈ (curve σ fun i => toPlane (v i))ᶜ,
      q ∉ inside (curve σ fun i => toPlane (v i)) → winding σ (fun i => toPlane (v i)) q = 0)
    (hτ : τ ≠ 0)
    (hv : ∀ k, winding σ (fun i => toPlane (v i)) (toPlane (v k)) +
      turnAt σ (fun i => toPlane (v i)) k = τ / 2) :
    ∑ᶠ z, winding σ (fun i => toPlane (v i)) (toPlane z) =
      τ * Nat.card {z : ℤ × ℤ | toPlane z ∈ inside (curve σ fun i => toPlane (v i))} +
        (τ / 2 * Nat.card {z : ℤ × ℤ | toPlane z ∈ curve σ fun i => toPlane (v i)} -
          ∑ k, turnAt σ (fun i => toPlane (v i)) k) := by
  classical
  set V : ι → ℝ × ℝ := fun i => toPlane (v i) with hV
  obtain ⟨R, hR⟩ := exists_norm_le V
  have hfb : {z : ℤ × ℤ | toPlane z ∈ curve σ V}.Finite :=
    (finite_lattice_ball R).subset fun z hz => norm_le_of_mem_curve hR hz
  have hfi : {z : ℤ × ℤ | toPlane z ∈ inside (curve σ V)}.Finite :=
    (finite_support_winding σ V).subset fun z hz => by
      rw [Function.mem_support, hin _ hz]; exact hτ
  -- a lattice point on the boundary has winding `τ / 2`, minus the turn if it is a vertex
  have hbd : ∀ z ∈ hfb.toFinset, winding σ V (toPlane z) =
      τ / 2 - ∑ k, if v k = z then turnAt σ V k else 0 := by
    intro z hz
    rw [Finite.mem_toFinset] at hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 (show toPlane z ∈ curve σ V from hz)
    have hvert : ∀ k, toPlane z = V k → winding σ V (toPlane z) =
        τ / 2 - ∑ k, if v k = z then turnAt σ V k else 0 := by
      intro k hk
      obtain rfl : z = v k := toPlane_injective hk
      have h1 : ∀ j, v j = v k ↔ j = k := fun j =>
        ⟨fun h2 => h.injective (congrArg toPlane h2), fun h2 => h2 ▸ rfl⟩
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ _), ← hv k]
      ring
    obtain ⟨t, h0, h1, ht⟩ := exists_of_mem_segment hk
    rcases h0.eq_or_lt with rfl | h0
    · exact hvert k (by rw [ht]; simp)
    rcases h1.eq_or_lt with rfl | h1
    · exact hvert (σ k) (by rw [ht]; simp)
    rw [Finset.sum_eq_zero, sub_zero, ht, h.winding_open k h0 h1, ← hv k]
    rintro j -
    rw [ite_eq_right]
    rintro rfl
    exact h.open_ne k j h0 h1 ht.symm
  have hdisj : Disjoint hfi.toFinset hfb.toFinset := Finset.disjoint_left.2 fun z hz hz' => by
    rw [Finite.mem_toFinset] at hz hz'
    exact hz.1 hz'
  rw [finsum_eq_sum_of_support_subset (s := hfi.toFinset ∪ hfb.toFinset),
    Finset.sum_union hdisj, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_eq_toFinset_card _ hfi, ncard_eq_toFinset_card _ hfb]
  · congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => τ), Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact fun z hz => hin _ (hfi.mem_toFinset.1 hz)
    · rw [Finset.sum_congr rfl hbd, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_comm, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left]
      exact hfb.mem_toFinset.2 (mem_iUnion.2 ⟨k, left_mem_segment ℝ _ _⟩)
  · intro z hz
    rw [Finset.coe_union, Finite.coe_toFinset, Finite.coe_toFinset]
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact hz (hout _ hcon.2 hcon.1)

end Assembly

end Proof

set_option linter.dupNamespace false in
/-- **Pick's theorem.** Let $n \ge 3$ and let $v_0, \dots, v_{n-1} \in \mathbb{Z}^2$ be integer
points such that the lattice polygon $P$ in $\mathbb{R}^2$ with vertices $v_0, \dots, v_{n-1}$ is
simple. Then the area of the region enclosed by the boundary of $P$ equals $I + B/2 - 1$, where
$I$ is the number of lattice points in that region and $B$ is the number of lattice points on the
boundary of $P$.

Source: G. Pick, *Geometrisches zur Zahlenlehre* (1899). Knill, *Some fundamental theorems in
mathematics*, §154. Via leanprover/lean-eval@38361be, problem `pick`. -/
theorem pick {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℤ × ℤ)
    (hsimple : IsSimple (latPoly v)) :
    area ((latPoly v).boundary (R := ℝ))
      = (interiorPts v : ℝ) + (boundaryPts v : ℝ) / 2 - 1 := by
  have h := isSimpleCycle_of_isSimple hn hsimple
  obtain ⟨τ, hτ, hv, hcl⟩ := h.classify ⟨0, by omega⟩
  have hin : ∀ q ∈ inside (curve (finRotate n) fun i => toPlane (v i)),
      winding (finRotate n) (fun i => toPlane (v i)) q = τ := fun q hq =>
    (hcl q hq.1).elim (fun h1 => h1.2) fun h1 => absurd hq.2 h1.1
  have hout : ∀ q ∈ (curve (finRotate n) fun i => toPlane (v i))ᶜ,
      q ∉ inside (curve (finRotate n) fun i => toPlane (v i)) →
        winding (finRotate n) (fun i => toPlane (v i)) q = 0 := fun q hq hq' =>
    (hcl q hq).elim (fun h1 => absurd ⟨hq, h1.1⟩ hq') fun h1 => h1.2
  have hsum := integral_winding_eq_finsum (finRotate n) v
  rw [integral_winding_eq_area hin hout, finsum_winding h hin hout hτ hv,
    h.sum_turnAt hn hv] at hsum
  rw [interiorPts, boundaryPts, boundary_eq_curve]
  refine mul_left_cancel₀ hτ (hsum.trans ?_)
  ring

end Geometry.PicksTheorem

end MathlibExt.Geometry.PicksTheoremWanted
