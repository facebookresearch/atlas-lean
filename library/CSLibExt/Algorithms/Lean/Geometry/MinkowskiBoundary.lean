/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MinkowskiConvexPolygons
import CSLibExt.Algorithms.Lean.Geometry.TriangleEdgeFunctions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Combination

/-!
# The linear-time Minkowski sum of two convex polygons

`minkowskiBoundary` computes the boundary of the Minkowski sum of two convex polygons, each given
by its vertices in either cyclic orientation. It orients both boundaries counterclockwise
(`normalizedBoundary`), rotates each edge list to its first edge in the angular order `Earlier`
(`prepareBoundary`, `firstEdgeIndex`), and walks the merged edge sequence, adding co-directed edges
(`walkMergedEdges`).

For inputs that list the vertices of strictly convex polygons (`TangentPolygon.IsCyclicConvex`),
`minkowskiConvexPolygons_spec` shows that `minkowskiBoundary` returns a strictly convex
counterclockwise polygon whose convex hull is the sum of the two hulls and whose edge vectors merge
those of the two oriented inputs cyclically, with at most `n + m` vertices, in time linear in
`n + m`. Its first two conjuncts are `Set.mem_add` and `ContinuousLinearMap.toExposed_add`.

## Proof outline

* After normalization and rotation, the edges of each boundary increase strictly in the angular
  order: consecutive edges turn left, and the first vertex is the only corner where the lower half
  of the directions turns into the upper half.
* Along the walk, each emitted edge leaves both boundaries weakly to its left at the current pair
  of vertices, which are therefore extreme in the outer normal direction of that edge.
* The merged edges again increase in angle and sum to zero, so every output vertex off an edge lies
  strictly left of it. A fan triangulation from the first output vertex shows that every point
  weakly left of all output edges lies in the hull of the output vertices.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 34, “Computing the Minkowski Sum of
  Convex Polygons”, Observation and Claim, pp. 200–201)][mount2020cmsc754]
-/

public section

set_option autoImplicit false

open scoped Pointwise

namespace Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

open Cslib.Algorithms.Lean

/-- Orient a cyclic boundary using its first three vertices; reverse a clockwise input. -/
noncomputable def normalizedBoundary {n : ℕ} (p : TangentPolygon ℝ n) : TangentPolygon ℝ n := by
  classical
  exact if direction (p.toArray[0]?.getD 0) (p.toArray[1]?.getD 0)
      (p.toArray[2]?.getD 0) < 0 then p else p.reverse

/-- Scan edge directions, retaining the index of the least angle. Each iteration reserves
20 elementary operations for the angular comparison, list access and index increment. -/
@[expose] noncomputable def scanFirstEdge (i : ℕ) (best : ℕ × (ℝ × ℝ)) :
    List (ℝ × ℝ) → TimeM ℕ (ℕ × (ℝ × ℝ)) := by
  classical
  exact fun es => match es with
    | [] => ⟨best, 1⟩
    | e :: es => do
      TimeM.tick 20
      scanFirstEdge (i + 1) (if Earlier e best.2 then (i, e) else best) es

/-- Find the starting edge by one scan, rather than sorting a cyclic boundary. -/
@[expose] noncomputable def firstEdgeIndex (es : List (ℝ × ℝ)) : TimeM ℕ ℕ :=
  match es with
  | [] => ⟨0, 1⟩
  | e :: es => do
    let best ← scanFirstEdge 1 (0, e) es
    pure best.1

/-- Normalize and rotate a boundary to its first angular edge. The additional budget covers
orientation, reversal, construction of edge differences, rotation and reading the start vertex. -/
noncomputable def prepareBoundary {n : ℕ} (p : TangentPolygon ℝ n) :
    TimeM ℕ ((ℝ × ℝ) × List (ℝ × ℝ)) := do
  TimeM.tick (20 * n + 20)
  let r := normalizedBoundary p
  let es := edgeVectors r
  let i ← firstEdgeIndex es
  pure (r.toArray[i]?.getD 0, es.rotate i)

/-- Emit the current vertex and advance along the earlier edge, adding equal-angle heads.
The budgets count angular tests, vector arithmetic, list operations and both output scalars.
Emit one vertex per step until the fuel runs out or both edge lists are empty. For complete
polygon boundaries and sufficient fuel, the final point is the starting point and is not
repeated. -/
@[expose] noncomputable def walkMergedEdges : ℕ → (ℝ × ℝ) → List (ℝ × ℝ) → List (ℝ × ℝ) →
    TimeM ℕ (List (ℝ × ℝ)) := by
  classical
  exact fun fuel z as bs => match fuel, as, bs with
    | 0, _, _ => ⟨[], 1⟩
    | _ + 1, [], [] => ⟨[], 1⟩
    | fuel + 1, a :: as, [] => do
      TimeM.tick 10
      let tail ← walkMergedEdges fuel (z + a) as []
      pure (z :: tail)
    | fuel + 1, [], b :: bs => do
      TimeM.tick 10
      let tail ← walkMergedEdges fuel (z + b) [] bs
      pure (z :: tail)
    | fuel + 1, a :: as, b :: bs => do
      TimeM.tick 50
      let next := if Earlier a b then (a, as, b :: bs)
        else if Earlier b a then (b, a :: as, bs) else (a + b, as, bs)
      let tail ← walkMergedEdges fuel (z + next.1) next.2.1 next.2.2
      pure (z :: tail)

/-- One algorithm for all input sizes. Elementary real arithmetic and comparisons, integer
index operations, array accesses and list-cell accesses/allocations have unit cost. The fixed
budgets above upper-bound these operations; no coordinate-dependent computation is supplied
as free data. Writing each output coordinate is charged. -/
noncomputable def minkowskiBoundary {n m : ℕ} (p : TangentPolygon ℝ n)
    (q : TangentPolygon ℝ m) : TimeM ℕ (List (ℝ × ℝ)) := do
  let a ← prepareBoundary p
  let b ← prepareBoundary q
  TimeM.tick 2
  walkMergedEdges (n + m) (a.1 + b.1) a.2 b.2

/-! ### Cross products -/

private theorem cross_self' (a : ℝ × ℝ) : cross a a = 0 := by
  simp only [cross]
  ring

private theorem cross_swap (a b : ℝ × ℝ) : cross b a = -cross a b := by
  simp only [cross]
  ring

private theorem cross_zero_right (a : ℝ × ℝ) : cross a 0 = 0 := by
  simp [cross]

private theorem cross_add_right (a b c : ℝ × ℝ) : cross a (b + c) = cross a b + cross a c := by
  simp only [cross, Prod.fst_add, Prod.snd_add]
  ring

private theorem cross_sub_right (a b c : ℝ × ℝ) : cross a (b - c) = cross a b - cross a c := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem cross_smul_left (r : ℝ) (a b : ℝ × ℝ) : cross (r • a) b = r * cross a b := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem cross_smul_right (r : ℝ) (a b : ℝ × ℝ) : cross a (r • b) = r * cross a b := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem cross_neg_neg (a b : ℝ × ℝ) : cross (-a) (-b) = cross a b := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem cross_sum_right (a : ℝ × ℝ) (s : Finset ℕ) (f : ℕ → ℝ × ℝ) :
    cross a (∑ l ∈ s, f l) = ∑ l ∈ s, cross a (f l) := by
  simp only [cross, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]

/-! ### The upper half of the directions -/

private theorem upper_add {a b : ℝ × ℝ} (ha : upper a) (hb : upper b) : upper (a + b) := by
  unfold upper at *
  simp only [Prod.fst_add, Prod.snd_add]
  rcases ha with ha | ⟨ha0, ha1⟩ <;> rcases hb with hb | ⟨hb0, hb1⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

private theorem upper_smul {r : ℝ} {a : ℝ × ℝ} (hr : 0 < r) (ha : upper a) : upper (r • a) := by
  unfold upper at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases ha with ha | ⟨ha0, ha1⟩
  · exact Or.inl (by positivity)
  · exact Or.inr ⟨by rw [ha0, mul_zero], by positivity⟩

private theorem upper_ne_zero {a : ℝ × ℝ} (ha : upper a) : a ≠ 0 := by
  rintro rfl
  simp [upper] at ha

private theorem not_upper_neg {a : ℝ × ℝ} (ha : upper a) : ¬upper (-a) := by
  unfold upper at *
  simp only [Prod.fst_neg, Prod.snd_neg]
  rintro (h | ⟨h0, h1⟩) <;> rcases ha with ha | ⟨ha0, ha1⟩ <;> linarith

private theorem upper_neg_of_not {a : ℝ × ℝ} (h0 : a ≠ 0) (ha : ¬upper a) : upper (-a) := by
  unfold upper at *
  simp only [Prod.fst_neg, Prod.snd_neg, neg_pos, neg_eq_zero]
  push Not at ha
  rcases ha.1.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, (ha.2 h).lt_of_ne fun h1 ↦ h0 ?_⟩
    exact Prod.ext h1 h

private theorem upper_smul_iff {r : ℝ} (hr : 0 < r) (a : ℝ × ℝ) : upper (r • a) ↔ upper a := by
  refine ⟨fun h ↦ ?_, upper_smul hr⟩
  have := upper_smul (inv_pos.2 hr) h
  rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this

private theorem pos_of_upper_smul {r : ℝ} {a : ℝ × ℝ} (h : upper (r • a)) (ha : upper a) :
    0 < r := by
  by_contra hr
  push Not at hr
  rcases hr.lt_or_eq with hr | rfl
  · have h' : upper ((-r) • a) := upper_smul (by linarith) ha
    rw [neg_smul] at h'
    exact not_upper_neg h h'
  · rw [zero_smul] at h
    exact upper_ne_zero h rfl

private theorem upper_add_smul {a b : ℝ × ℝ} {r : ℝ} (ha : upper a) (hr : 0 ≤ r) (hb : upper b) :
    upper (a + r • b) := by
  rcases hr.lt_or_eq with hr | rfl
  · exact upper_add ha (upper_smul hr hb)
  · rwa [zero_smul, add_zero]

/-! ### The angular order `Earlier` -/

private theorem earlier_irrefl (a : ℝ × ℝ) : ¬Earlier a a := by
  rintro (⟨h1, h2⟩ | ⟨-, h⟩)
  · exact h2 h1
  · rw [cross_self'] at h
    exact lt_irrefl _ h

private theorem ne_zero_of_cross_pos {a b : ℝ × ℝ} (h : 0 < cross a b) : b ≠ 0 := by
  rintro rfl
  rw [cross_zero_right] at h
  exact lt_irrefl _ h

private theorem ne_zero_of_cross_pos' {a b : ℝ × ℝ} (h : 0 < cross a b) : a ≠ 0 := by
  rintro rfl
  rw [cross_swap, cross_zero_right, neg_zero] at h
  exact lt_irrefl _ h

private theorem earlier_ne_zero {a b : ℝ × ℝ} (h : Earlier a b) : a ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact upper_ne_zero h
  · exact ne_zero_of_cross_pos' h

private theorem upper_of_earlier {a b : ℝ × ℝ} (h : Earlier a b) (hb : upper b) : upper a := by
  rcases h with ⟨ha, -⟩ | ⟨hab, -⟩
  · exact ha
  · exact hab.2 hb

private theorem cross_pos_of_earlier {a b : ℝ × ℝ} (h : Earlier a b) (hab : upper a ↔ upper b) :
    0 < cross a b := by
  rcases h with ⟨ha, hb⟩ | ⟨-, h⟩
  · exact absurd (hab.1 ha) hb
  · exact h

private theorem cross_pos_trans {a b c : ℝ × ℝ} (ha : upper a) (hb : upper b) (hc : upper c)
    (hab : 0 < cross a b) (hbc : 0 < cross b c) : 0 < cross a c := by
  have key : cross a c • b = cross a b • c + cross b c • a := by
    ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] <;> ring
  have h : upper (cross a c • b) := key ▸ upper_add (upper_smul hab hc) (upper_smul hbc ha)
  exact pos_of_upper_smul h hb

private theorem earlier_trans {a b c : ℝ × ℝ} (hab : Earlier a b) (hbc : Earlier b c) :
    Earlier a c := by
  by_cases ha : upper a <;> by_cases hb : upper b <;> by_cases hc : upper c
  · exact Or.inr ⟨iff_of_true ha hc, cross_pos_trans ha hb hc
      (cross_pos_of_earlier hab (iff_of_true ha hb)) (cross_pos_of_earlier hbc (iff_of_true hb hc))⟩
  · exact Or.inl ⟨ha, hc⟩
  · exact absurd (upper_of_earlier hbc hc) hb
  · exact Or.inl ⟨ha, hc⟩
  · exact absurd (upper_of_earlier hab hb) ha
  · exact absurd (upper_of_earlier hab hb) ha
  · exact absurd (upper_of_earlier hbc hc) hb
  · have h1 := cross_pos_of_earlier hab (iff_of_false ha hb)
    have h2 := cross_pos_of_earlier hbc (iff_of_false hb hc)
    have h3 := cross_pos_trans (upper_neg_of_not (ne_zero_of_cross_pos' h1) ha)
      (upper_neg_of_not (ne_zero_of_cross_pos h1) hb)
      (upper_neg_of_not (ne_zero_of_cross_pos h2) hc)
      (by rwa [cross_neg_neg]) (by rwa [cross_neg_neg])
    rw [cross_neg_neg] at h3
    exact Or.inr ⟨iff_of_false ha hc, h3⟩

private theorem earlier_smul_left {r : ℝ} (hr : 0 < r) (a b : ℝ × ℝ) :
    Earlier (r • a) b ↔ Earlier a b := by
  unfold Earlier
  rw [upper_smul_iff hr, cross_smul_left, mul_pos_iff_of_pos_left hr]

private theorem earlier_smul_right {r : ℝ} (hr : 0 < r) (a b : ℝ × ℝ) :
    Earlier a (r • b) ↔ Earlier a b := by
  unfold Earlier
  rw [upper_smul_iff hr, cross_smul_right, mul_pos_iff_of_pos_left hr]

private theorem coDirected_of_not_earlier {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ¬Earlier a b) (h2 : ¬Earlier b a) : CoDirected a b := by
  have hiff : upper a ↔ upper b := by
    constructor
    · intro hu
      by_contra hv
      exact h1 (Or.inl ⟨hu, hv⟩)
    · intro hv
      by_contra hu
      exact h2 (Or.inl ⟨hv, hu⟩)
  have hc1 : ¬0 < cross a b := fun h ↦ h1 (Or.inr ⟨hiff, h⟩)
  have hc2 : ¬0 < cross b a := fun h ↦ h2 (Or.inr ⟨hiff.symm, h⟩)
  rw [cross_swap] at hc2
  have hc : a.1 * b.2 - b.1 * a.2 = 0 := by
    have : cross a b = 0 := by linarith [not_lt.1 hc1, not_lt.1 hc2]
    simpa [cross] using this
  have hd : 0 < a.1 ^ 2 + a.2 ^ 2 := by
    rcases (show a.1 ≠ 0 ∨ a.2 ≠ 0 by
      by_contra h
      push Not at h
      exact ha (Prod.ext h.1 h.2)) with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
  set r := (a.1 * b.1 + a.2 * b.2) / (a.1 ^ 2 + a.2 ^ 2) with hr
  have hb' : b = r • a := by
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, hr]
      field_simp
      linear_combination (-a.2) * hc
    · simp only [Prod.smul_snd, smul_eq_mul, hr]
      field_simp
      linear_combination a.1 * hc
  refine ⟨ha, r, ?_, hb'⟩
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · exfalso
    have hrb : b = (-r) • (-a) := by rw [hb', smul_neg, neg_smul, neg_neg]
    have key : upper b ↔ upper (-a) := by rw [hrb, upper_smul_iff (by linarith)]
    by_cases hu : upper a
    · exact not_upper_neg hu (key.1 (hiff.1 hu))
    · exact hu (hiff.2 (key.2 (upper_neg_of_not ha hu)))
  · exact absurd (by rw [hb', hzero, zero_smul]) hb
  · exact hpos

private theorem CoDirected.symm {a b : ℝ × ℝ} (h : CoDirected a b) : CoDirected b a := by
  obtain ⟨ha, r, hr, rfl⟩ := h
  refine ⟨?_, r⁻¹, inv_pos.2 hr, ?_⟩
  · intro h0
    rw [smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hr.ne' h0
    · exact ha h0
  · rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem CoDirected.earlier_left_iff {a b c : ℝ × ℝ} (h : CoDirected a b) :
    Earlier a c ↔ Earlier b c := by
  obtain ⟨-, r, hr, rfl⟩ := h
  exact (earlier_smul_left hr a c).symm

private theorem CoDirected.add_eq {a b : ℝ × ℝ} (h : CoDirected a b) :
    ∃ r : ℝ, 0 < r ∧ a + b = r • a := by
  obtain ⟨-, r, hr, rfl⟩ := h
  exact ⟨1 + r, by linarith, by rw [add_smul, one_smul]⟩

/-! ### Sign lemmas for turning edges -/

/-- A vector strictly between two consecutive edges of a convex corner, in the angular order, lies
weakly left of the first edge, and the second edge lies weakly left of it. -/
private theorem sandwich_mid {A c B : ℝ × ℝ} (hAc : Earlier A c) (hcB : Earlier c B)
    (hAB : 0 < cross A B) : 0 ≤ cross A c ∧ 0 ≤ cross c B := by
  by_cases hA : upper A <;> by_cases hc : upper c <;> by_cases hB : upper B
  · exact ⟨(cross_pos_of_earlier hAc (iff_of_true hA hc)).le,
      (cross_pos_of_earlier hcB (iff_of_true hc hB)).le⟩
  · have h1 := cross_pos_of_earlier hAc (iff_of_true hA hc)
    have hB' := upper_neg_of_not (ne_zero_of_cross_pos hAB) hB
    have key : cross c B • A = cross A c • (-B) + cross A B • c := by
      ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
    have h := key ▸ upper_add (upper_smul h1 hB') (upper_smul hAB hc)
    exact ⟨h1.le, (pos_of_upper_smul h hA).le⟩
  · exact absurd (upper_of_earlier hcB hB) hc
  · have h2 := cross_pos_of_earlier hcB (iff_of_false hc hB)
    have hc' := upper_neg_of_not (earlier_ne_zero hcB) hc
    have hB' := upper_neg_of_not (ne_zero_of_cross_pos hAB) hB
    have key : cross A c • (-B) = cross A B • (-c) + cross c B • A := by
      ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
    have h := key ▸ upper_add (upper_smul hAB hc') (upper_smul h2 hA)
    exact ⟨(pos_of_upper_smul h hB').le, h2.le⟩
  · exact absurd (upper_of_earlier hAc hc) hA
  · exact absurd (upper_of_earlier hAc hc) hA
  · exact absurd (upper_of_earlier hcB hB) hc
  · exact ⟨(cross_pos_of_earlier hAc (iff_of_false hA hc)).le,
      (cross_pos_of_earlier hcB (iff_of_false hc hB)).le⟩

/-- The corner where the lower half of the directions turns into the upper half, approached
from the second edge. -/
private theorem sandwich_wrap_in {A c B : ℝ × ℝ} (hcB : Earlier c B) (hA : upper (-A))
    (hB : upper B) (hAB : 0 < cross A B) : 0 ≤ cross A c ∧ 0 ≤ cross c B := by
  have hc := upper_of_earlier hcB hB
  have h2 := cross_pos_of_earlier hcB (iff_of_true hc hB)
  have key : cross A c • B = cross A B • c + cross c B • (-A) := by
    ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
  have h := key ▸ upper_add (upper_smul hAB hc) (upper_smul h2 hA)
  exact ⟨(pos_of_upper_smul h hB).le, h2.le⟩

/-- The same corner, approached from the first edge. -/
private theorem sandwich_wrap_out {A c B : ℝ × ℝ} (hAc : Earlier A c) (hA : upper (-A))
    (hB : upper B) (hAB : 0 < cross A B) : 0 ≤ cross A c ∧ 0 ≤ cross c B := by
  have hA' : ¬upper A := fun h ↦ not_upper_neg h hA
  have hc : ¬upper c := fun h ↦ hA' (upper_of_earlier hAc h)
  have h1 := cross_pos_of_earlier hAc (iff_of_false hA' hc)
  have hc' := upper_neg_of_not (ne_zero_of_cross_pos h1) hc
  have key : cross c B • (-A) = cross A c • B + cross A B • (-c) := by
    ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
  have h := key ▸ upper_add (upper_smul h1 hB) (upper_smul hAB hc')
  exact ⟨h1.le, (pos_of_upper_smul h hA).le⟩

/-- For a direction `c` between the two edges at a convex corner, `cross c` is minimized at the
corner over every point weakly left of both edges. -/
private theorem corner_nonneg {Ain Aout W c : ℝ × ℝ} (hD : 0 < cross Ain Aout)
    (hout : 0 ≤ cross Aout W) (hin : 0 ≤ cross Ain W) (hc1 : 0 ≤ cross Ain c)
    (hc2 : 0 ≤ cross c Aout) : 0 ≤ cross c W := by
  have key : cross Ain Aout * cross c W =
      cross Ain W * cross c Aout + cross Aout W * cross Ain c := by
    simp only [cross]
    ring
  have h : 0 ≤ cross Ain Aout * cross c W := key ▸ add_nonneg (mul_nonneg hin hc2)
    (mul_nonneg hout hc1)
  exact (mul_nonneg_iff_of_pos_left hD).mp h

/-- At a corner where a lower edge turns into an upper edge, every other point weakly left of
both edges is reached from the corner by an `upper` vector. -/
private theorem upper_of_corner {Ain Aout W : ℝ × ℝ} (hD : 0 < cross Ain Aout) (hin' : upper (-Ain))
    (hout' : upper Aout) (hout : 0 ≤ cross Aout W) (hin : 0 ≤ cross Ain W) (hW : W ≠ 0) :
    upper W := by
  have key : cross Ain Aout • W = cross Ain W • Aout + cross Aout W • (-Ain) := by
    ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
  rw [← upper_smul_iff hD, key]
  rcases hin.lt_or_eq with h1 | h1
  · exact upper_add_smul (upper_smul h1 hout') hout hin'
  · rcases hout.lt_or_eq with h2 | h2
    · rw [← h1, zero_smul, zero_add]
      exact upper_smul h2 hin'
    · exfalso
      have h0 : cross Ain Aout • W = 0 := by rw [key, ← h1, ← h2, zero_smul, zero_smul, add_zero]
      rw [smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hD.ne' h0
      · exact hW h0

/-- If a lower vector `a` lies weakly right of an upper vector `u`, then every lower vector `b`
strictly left of `a` lies strictly right of `u`. -/
private theorem cross_neg_of_upper_lower {u a b : ℝ × ℝ} (hu : upper u) (ha : upper (-a))
    (hb : upper (-b)) (hab : 0 < cross a b) (hua : cross u a ≤ 0) : cross u b < 0 := by
  have key : cross u b • a = cross a b • u + (-cross u a) • (-b) := by
    ext <;> simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
  have h : upper (cross u b • a) := key ▸ upper_add_smul (upper_smul hab hu) (by linarith) hb
  have h' : upper ((-cross u b) • (-a)) := by rwa [neg_smul, smul_neg, neg_neg]
  have := pos_of_upper_smul h' ha
  linarith

/-- The edge from the `σ`-th vertex of a periodic vertex sequence to the next one. -/
private def edgeAt (V : ℕ → ℝ × ℝ) (σ : ℕ) : ℝ × ℝ := V (σ + 1) - V σ

/-- A periodic vertex sequence of a strictly convex counterclockwise polygon with `n` vertices:
every vertex off an edge lies strictly to its left. -/
private structure IsCCW (n : ℕ) (V : ℕ → ℝ × ℝ) : Prop where
  three_le : 3 ≤ n
  mod_eq : ∀ σ, V (σ % n) = V σ
  convex : ∀ σ τ, σ < n → τ < n → τ ≠ σ → τ ≠ (σ + 1) % n →
    0 < cross (edgeAt V σ) (V τ - V σ)
  inj : ∀ σ τ, σ < n → τ < n → V σ = V τ → σ = τ

private theorem mod_add_ne {n σ d : ℕ} (hd : 0 < d) (hdn : d < n) : (σ + d) % n ≠ σ % n := by
  intro h
  have h' : d % n = 0 % n := Nat.ModEq.add_left_cancel' σ (by simpa [Nat.ModEq] using h)
  rw [Nat.mod_eq_of_lt hdn, Nat.zero_mod] at h'
  omega

private theorem eq_of_add_mod_eq {n i σ τ : ℕ} (hσ : σ < n) (hτ : τ < n)
    (h : (i + σ) % n = (i + τ) % n) : σ = τ := by
  have h' : σ % n = τ % n := Nat.ModEq.add_left_cancel' i h
  rwa [Nat.mod_eq_of_lt hσ, Nat.mod_eq_of_lt hτ] at h'

private theorem IsCCW.pos {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) : 0 < n := by
  have := h.three_le
  omega

private theorem IsCCW.eq_of_mod {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) {σ τ : ℕ}
    (hστ : σ % n = τ % n) : V σ = V τ := by
  rw [← h.mod_eq σ, hστ, h.mod_eq]

private theorem IsCCW.add_n {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ : ℕ) : V (σ + n) = V σ :=
  h.eq_of_mod (by rw [Nat.add_mod_right])

private theorem IsCCW.edgeAt_add_n {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ : ℕ) :
    edgeAt V (σ + n) = edgeAt V σ := by
  unfold edgeAt
  rw [show σ + n + 1 = σ + 1 + n by omega, h.add_n, h.add_n]

private theorem IsCCW.edgeAt_mod {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ : ℕ) :
    edgeAt V (σ % n) = edgeAt V σ := by
  unfold edgeAt
  rw [h.mod_eq, h.eq_of_mod (σ := σ % n + 1) (τ := σ + 1) (by rw [Nat.mod_add_mod])]

private theorem IsCCW.convex' {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ τ : ℕ)
    (h1 : τ % n ≠ σ % n) (h2 : τ % n ≠ (σ + 1) % n) :
    0 < cross (edgeAt V σ) (V τ - V σ) := by
  have hn := h.pos
  have := h.convex (σ % n) (τ % n) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h1
    (by rwa [Nat.mod_add_mod])
  rwa [h.edgeAt_mod, h.mod_eq, h.mod_eq] at this

private theorem IsCCW.weak {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ τ : ℕ) :
    0 ≤ cross (edgeAt V σ) (V τ - V σ) := by
  by_cases h1 : τ % n = σ % n
  · rw [h.eq_of_mod h1, sub_self, cross_zero_right]
  by_cases h2 : τ % n = (σ + 1) % n
  · rw [h.eq_of_mod h2]
    exact (cross_self' _).ge
  exact (h.convex' σ τ h1 h2).le

private theorem IsCCW.weak_prev {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ τ : ℕ) :
    0 ≤ cross (edgeAt V σ) (V τ - V (σ + 1)) := by
  have e : V τ - V (σ + 1) = (V τ - V σ) - edgeAt V σ := by
    unfold edgeAt
    abel
  rw [e, cross_sub_right, cross_self', sub_zero]
  exact h.weak σ τ

private theorem IsCCW.turn {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ : ℕ) :
    0 < cross (edgeAt V σ) (edgeAt V (σ + 1)) := by
  have h3 := h.three_le
  have := h.convex' σ (σ + 2) (mod_add_ne (by norm_num) (by omega))
    (by rw [show σ + 2 = σ + 1 + 1 by omega]; exact mod_add_ne (by norm_num) (by omega))
  have e : edgeAt V (σ + 1) = (V (σ + 2) - V σ) - edgeAt V σ := by
    unfold edgeAt
    rw [show σ + 1 + 1 = σ + 2 by omega]
    abel
  rwa [e, cross_sub_right, cross_self', sub_zero]

private theorem IsCCW.edgeAt_ne {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (σ : ℕ) : edgeAt V σ ≠ 0 :=
  ne_zero_of_cross_pos' (h.turn σ)

private theorem IsCCW.edgeAt_prev {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (s : ℕ) :
    edgeAt V (s + n - 1) = if s = 0 then edgeAt V (n - 1) else edgeAt V (s - 1) := by
  have := h.pos
  split_ifs with hs
  · rw [hs, zero_add]
  · rw [show s + n - 1 = s - 1 + n by omega, h.edgeAt_add_n]

private theorem IsCCW.turn_in {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (s : ℕ) :
    0 < cross (edgeAt V (s + n - 1)) (edgeAt V s) := by
  have := h.pos
  have ht := h.turn (s + n - 1)
  rwa [show s + n - 1 + 1 = s + n by omega, h.edgeAt_add_n] at ht

/-- The vertex `V s` minimizes `cross c` over the polygon whenever `c` lies between the edges
meeting at `V s`. -/
private theorem IsCCW.extreme {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (s : ℕ) {c : ℝ × ℝ}
    (hc1 : 0 ≤ cross (edgeAt V (s + n - 1)) c) (hc2 : 0 ≤ cross c (edgeAt V s)) (τ : ℕ) :
    0 ≤ cross c (V τ - V s) := by
  have := h.pos
  have hin := h.weak_prev (s + n - 1) τ
  rw [show s + n - 1 + 1 = s + n by omega, h.add_n] at hin
  exact corner_nonneg (h.turn_in s) (h.weak s τ) hin hc1 hc2

private theorem IsCCW.sum_edgeAt {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) :
    ∑ σ ∈ Finset.range n, edgeAt V σ = 0 := by
  unfold edgeAt
  rw [Finset.sum_range_sub, ← zero_add n, h.add_n, sub_self]

private theorem upper_sum_range (f : ℕ → ℝ × ℝ) (k : ℕ) (hf : ∀ i < k + 1, upper (f i)) :
    upper (∑ i ∈ Finset.range (k + 1), f i) := by
  induction k with
  | zero => simpa using hf 0 (by norm_num)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact upper_add (ih fun i hi ↦ hf i (by omega)) (hf (k + 1) (by omega))

private theorem IsCCW.upper_first {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V)
    (hmin : ∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) : upper (edgeAt V 0) := by
  by_contra h0
  have hall : ∀ σ, upper (-edgeAt V σ) := fun σ ↦
    upper_neg_of_not (h.edgeAt_ne σ) fun hσ ↦ hmin σ (Or.inl ⟨hσ, h0⟩)
  have hn := h.pos
  have hsum := upper_sum_range (fun σ ↦ -edgeAt V σ) (n - 1) fun i _ ↦ hall i
  rw [Nat.sub_add_cancel hn, Finset.sum_neg_distrib, h.sum_edgeAt, neg_zero] at hsum
  exact upper_ne_zero hsum rfl

private theorem IsCCW.lower_last {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V)
    (hmin : ∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) : upper (-edgeAt V (n - 1)) := by
  have hturn := h.turn_in 0
  rw [zero_add] at hturn
  refine upper_neg_of_not (h.edgeAt_ne _) fun hu ↦ ?_
  exact hmin (n - 1) (Or.inr ⟨iff_of_true hu (h.upper_first hmin), hturn⟩)

private theorem IsCCW.chain {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V)
    (hmin : ∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) (σ : ℕ) (hσ : σ + 1 < n) :
    Earlier (edgeAt V σ) (edgeAt V (σ + 1)) := by
  have ht := h.turn σ
  by_cases h1 : upper (edgeAt V σ) <;> by_cases h2 : upper (edgeAt V (σ + 1))
  · exact Or.inr ⟨iff_of_true h1 h2, ht⟩
  · exact Or.inl ⟨h1, h2⟩
  · exfalso
    have hne : V 0 - V (σ + 1) ≠ 0 := by
      intro h0
      have := h.inj 0 (σ + 1) h.pos hσ (sub_eq_zero.1 h0)
      omega
    have hW1 : upper (V 0 - V (σ + 1)) :=
      upper_of_corner ht (upper_neg_of_not (h.edgeAt_ne σ) h1) h2 (h.weak (σ + 1) 0)
        (h.weak_prev σ 0) hne
    have hturn := h.turn_in 0
    rw [zero_add] at hturn
    have hin := h.weak_prev (n - 1) (σ + 1)
    have hV : V (n - 1 + 1) = V 0 := by
      rw [Nat.sub_add_cancel h.pos]
      simpa using h.add_n 0
    rw [hV] at hin
    have hW2 : upper (V (σ + 1) - V 0) :=
      upper_of_corner hturn (h.lower_last hmin) (h.upper_first hmin) (h.weak 0 (σ + 1)) hin
        (fun h0 ↦ hne (by rw [← neg_sub, h0, neg_zero]))
    exact not_upper_neg hW1 (by rwa [neg_sub])
  · exact Or.inr ⟨iff_of_false h1 h2, ht⟩

private theorem IsCCW.sorted {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V)
    (hmin : ∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) {σ τ : ℕ} (hστ : σ < τ) (hτ : τ < n) :
    Earlier (edgeAt V σ) (edgeAt V τ) := by
  induction τ, hστ using Nat.le_induction with
  | base => exact h.chain hmin σ hτ
  | succ τ hτ' ih => exact earlier_trans (ih (by omega)) (h.chain hmin τ hτ)

/-! ### From vectors to periodic vertex sequences -/

private theorem direction_eq_neg_cross (a b c : ℝ × ℝ) :
    direction a b c = -cross (b - a) (c - a) := by
  unfold direction
  rw [cross_swap]

private theorem direction_swap (a b c : ℝ × ℝ) : direction b a c = -direction a b c := by
  simp only [direction, cross, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Every vertex off an edge is strictly left of it, in natural-number indices. -/
private def CCWAlt {n : ℕ} (r : TangentPolygon ℝ n) : Prop :=
  3 ≤ n ∧ Function.Injective (fun i : Fin n ↦ r[i]) ∧
    ∀ σ τ (hσ : σ < n) (hτ : τ < n), τ ≠ σ → τ ≠ (σ + 1) % n →
      direction r[σ] (r[(σ + 1) % n]'(Nat.mod_lt _ (by omega))) r[τ] < 0

private theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i.val + 1) % n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · have : (i : ℕ) + 1 < k + 1 := by
      have := Fin.val_lt_last h
      omega
    rw [Nat.mod_eq_of_lt this]

private theorem isCCW_of_alt {n : ℕ} {r : TangentPolygon ℝ n} (hr : CCWAlt r) (i₀ : ℕ) :
    IsCCW n (fun σ ↦ r[(i₀ + σ) % n]'(Nat.mod_lt _ (by have := hr.1; omega))) := by
  obtain ⟨h3, hinj, hconv⟩ := hr
  have hn : 0 < n := by omega
  refine ⟨h3, fun σ ↦ ?_, fun σ τ hσ hτ h1 h2 ↦ ?_, fun σ τ hσ hτ he ↦ ?_⟩
  · exact getElem_congr_idx (by rw [Nat.add_mod_mod])
  · have hs : (i₀ + (σ + 1)) % n = ((i₀ + σ) % n + 1) % n := by
      rw [Nat.mod_add_mod, add_assoc]
    have h1' : (i₀ + τ) % n ≠ (i₀ + σ) % n := fun h ↦ h1 (eq_of_add_mod_eq hτ hσ h)
    have h2' : (i₀ + τ) % n ≠ ((i₀ + σ) % n + 1) % n := by
      rw [← hs]
      intro h
      have := Nat.ModEq.add_left_cancel' i₀ h
      rw [Nat.ModEq, Nat.mod_eq_of_lt hτ] at this
      exact h2 this
    have := hconv _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h1' h2'
    rw [direction_eq_neg_cross, neg_lt_zero] at this
    unfold edgeAt
    simp only
    rwa [getElem_congr_idx (c := r) hs]
  · have := hinj (a₁ := ⟨_, Nat.mod_lt (i₀ + σ) hn⟩) (a₂ := ⟨_, Nat.mod_lt (i₀ + τ) hn⟩) he
    exact eq_of_add_mod_eq hσ hτ (Fin.mk.inj_iff.1 this)

private theorem counterclockwise_of_alt {n : ℕ} {r : TangentPolygon ℝ n} (hr : CCWAlt r) :
    Counterclockwise r := by
  obtain ⟨h3, hinj, hconv⟩ := hr
  have hn : 0 < n := by omega
  refine ⟨⟨h3, hinj, Or.inl fun i j hji hjn ↦ ?_⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
  · have h1 : (j : ℕ) ≠ i := fun h ↦ hji (Fin.ext h)
    have h2 : (j : ℕ) ≠ (i.val + 1) % n := fun h ↦ hjn (Fin.ext h)
    exact hconv i j i.isLt j.isLt h1 h2
  · have e : ((finRotate n ⟨0, by omega⟩ : Fin n) : ℕ) = (0 + 1) % n := val_finRotate _
    have := hconv 0 2 hn (by omega) (by norm_num) (by rw [Nat.mod_eq_of_lt (by omega)]; norm_num)
    simp only [Fin.getElem_fin]
    rwa [getElem_congr_idx (c := r) e]

/-- Alternative 2 of `IsCyclicConvex` for `p` gives alternative 1 for its reversal. -/
private theorem alt_reverse {n : ℕ} (p : TangentPolygon ℝ n) (h3 : 3 ≤ n)
    (halt : ∀ σ τ (hσ : σ < n) (hτ : τ < n), τ ≠ σ → τ ≠ (σ + 1) % n →
      0 < direction p[σ] (p[(σ + 1) % n]'(Nat.mod_lt _ (by omega))) p[τ])
    (σ τ : ℕ) (hσ : σ < n) (hτ : τ < n) (h1 : τ ≠ σ) (h2 : τ ≠ (σ + 1) % n) :
    direction p.reverse[σ] (p.reverse[(σ + 1) % n]'(Nat.mod_lt _ (by omega))) p.reverse[τ] < 0 := by
  have hn : 0 < n := by omega
  simp only [Vector.getElem_reverse]
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = n - 1 - (σ + 1) % n := ⟨_, rfl⟩
  have hσ'n : σ' < n := by omega
  have hnext : (σ' + 1) % n = n - 1 - σ := by
    rcases Nat.lt_or_ge (σ + 1) n with h | h
    · rw [hσ', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hσn : σ + 1 = n := by omega
      rw [hσ', hσn, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel hn, Nat.mod_self]
      omega
  have hmod : (σ + 1) % n < n := Nat.mod_lt _ hn
  have h1' : n - 1 - τ ≠ σ' := by omega
  have h2' : n - 1 - τ ≠ (σ' + 1) % n := by rw [hnext]; omega
  have := halt σ' (n - 1 - τ) hσ'n (by omega) h1' h2'
  rw [getElem_congr_idx (c := p) hnext] at this
  rw [getElem_congr_idx (c := p) hσ'.symm, direction_swap]
  linarith

private theorem normalizedBoundary_alt {n : ℕ} (p : TangentPolygon ℝ n) (hp : p.IsCyclicConvex) :
    CCWAlt (normalizedBoundary p) := by
  obtain ⟨h3, hinj, halt⟩ := hp
  have hn : 0 < n := by omega
  have hnat : ∀ (s : ℝ → Prop),
      (∀ i j : Fin n, j ≠ i → j ≠ ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ →
        s (direction p[i] p[(⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n)]
          p[j])) →
      ∀ σ τ (hσ : σ < n) (hτ : τ < n), τ ≠ σ → τ ≠ (σ + 1) % n →
        s (direction p[σ] (p[(σ + 1) % n]'(Nat.mod_lt _ (by omega))) p[τ]) := by
    intro s hs σ τ hσ hτ h1 h2
    exact hs ⟨σ, hσ⟩ ⟨τ, hτ⟩ (fun h ↦ h1 (Fin.mk.inj_iff.1 h))
      (fun h ↦ h2 (Fin.mk.inj_iff.1 h))
  have h012 : direction (p.toArray[0]?.getD 0) (p.toArray[1]?.getD 0) (p.toArray[2]?.getD 0) =
      direction p[0] p[1] p[2] := by
    simp [show 0 < n by omega, show 1 < n by omega, show 2 < n by omega]
  have hidx : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
  unfold normalizedBoundary
  rcases halt with halt | halt
  · have hneg := hnat (· < 0) halt
    have h0 := hneg 0 2 hn (by omega) (by norm_num) (by rw [hidx]; norm_num)
    rw [getElem_congr_idx (c := p) hidx] at h0
    rw [ite_eq_left (h012 ▸ h0)]
    exact ⟨h3, hinj, hneg⟩
  · have hpos := hnat (0 < ·) halt
    have h0 := hpos 0 2 hn (by omega) (by norm_num) (by rw [hidx]; norm_num)
    rw [getElem_congr_idx (c := p) hidx] at h0
    rw [ite_eq_right (by rw [h012]; exact not_lt.2 h0.le)]
    refine ⟨h3, fun i j he ↦ ?_, alt_reverse p h3 hpos⟩
    simp only [Fin.getElem_fin, Vector.getElem_reverse] at he
    have := hinj (a₁ := ⟨n - 1 - i, by omega⟩) (a₂ := ⟨n - 1 - j, by omega⟩) he
    have := Fin.mk.inj_iff.1 this
    exact Fin.ext (by omega)

/-! ### The scan for the first edge -/

private theorem scanFirstEdge_time (l : List (ℝ × ℝ)) :
    ∀ (i : ℕ) (best : ℕ × (ℝ × ℝ)), (scanFirstEdge i best l).time = 20 * l.length + 1 := by
  induction l with
  | nil =>
    intro i best
    simp [scanFirstEdge]
  | cons e l ih =>
    intro i best
    simp only [scanFirstEdge, TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih ⊢
    rw [ih]
    ring

private theorem scanFirstEdge_spec (l : List (ℝ × ℝ)) :
    ∀ (pre : List (ℝ × ℝ)) (best : ℕ × (ℝ × ℝ)) (hb : best.1 < pre.length),
      pre[best.1] = best.2 → (∀ e ∈ pre, ¬Earlier e best.2) →
      ∃ h : (scanFirstEdge pre.length best l).ret.1 < (pre ++ l).length,
        (pre ++ l)[(scanFirstEdge pre.length best l).ret.1] =
          (scanFirstEdge pre.length best l).ret.2 ∧
        ∀ e ∈ pre ++ l, ¬Earlier e (scanFirstEdge pre.length best l).ret.2 := by
  induction l with
  | nil =>
    intro pre best hb hbe hmin
    simp only [scanFirstEdge, List.append_nil]
    exact ⟨hb, hbe, hmin⟩
  | cons e l ih =>
    intro pre best hb hbe hmin
    rw [show pre ++ e :: l = pre ++ [e] ++ l by simp]
    by_cases he : Earlier e best.2
    · have hret : (scanFirstEdge pre.length best (e :: l)).ret =
          (scanFirstEdge (pre ++ [e]).length (pre.length, e) l).ret := by
        simp [scanFirstEdge, he]
      rw [hret]
      refine ih (pre ++ [e]) (pre.length, e) (by simp) (by simp) ?_
      intro e' he'
      rcases List.mem_append.1 he' with he' | he'
      · exact fun h ↦ hmin e' he' (earlier_trans h he)
      · rw [List.mem_singleton.1 he']
        exact earlier_irrefl e
    · have hret : (scanFirstEdge pre.length best (e :: l)).ret =
          (scanFirstEdge (pre ++ [e]).length best l).ret := by
        simp [scanFirstEdge, he]
      rw [hret]
      refine ih (pre ++ [e]) best (by simp; omega) ?_ ?_
      · rw [List.getElem_append_left hb]
        exact hbe
      · intro e' he'
        rcases List.mem_append.1 he' with he' | he'
        · exact hmin e' he'
        · rwa [List.mem_singleton.1 he']

private theorem firstEdgeIndex_spec (es : List (ℝ × ℝ)) (hes : es ≠ []) :
    ∃ h : (firstEdgeIndex es).ret < es.length,
      ∀ e ∈ es, ¬Earlier e es[(firstEdgeIndex es).ret] := by
  obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hes
  obtain ⟨h1, h2, h3⟩ := scanFirstEdge_spec l [e] (0, e) (by simp) (by simp)
    (by simpa using earlier_irrefl e)
  have hret : (firstEdgeIndex (e :: l)).ret = (scanFirstEdge [e].length (0, e) l).ret.1 := by
    simp [firstEdgeIndex]
  simp only [List.singleton_append] at h1 h2 h3
  rw [hret]
  exact ⟨h1, by rw [h2]; exact h3⟩

private theorem firstEdgeIndex_time (es : List (ℝ × ℝ)) :
    (firstEdgeIndex es).time ≤ 20 * es.length + 1 := by
  cases es with
  | nil => simp [firstEdgeIndex]
  | cons e l =>
    simp only [firstEdgeIndex, TimeM.time_bind, TimeM.time_pure, scanFirstEdge_time,
      List.length_cons]
    omega

/-! ### Preparing one boundary -/

private theorem range_normalizedBoundary {n : ℕ} (p : TangentPolygon ℝ n) (σ : ℕ) (hσ : σ < n) :
    ∃ i : Fin n, (normalizedBoundary p)[σ] = p[i] := by
  unfold normalizedBoundary
  split_ifs
  · exact ⟨⟨σ, hσ⟩, rfl⟩
  · exact ⟨⟨n - 1 - σ, by omega⟩, by simp [Vector.getElem_reverse]⟩

private theorem range_normalizedBoundary' {n : ℕ} (p : TangentPolygon ℝ n) (i : Fin n) :
    ∃ σ, ∃ hσ : σ < n, p[i] = (normalizedBoundary p)[σ] := by
  unfold normalizedBoundary
  split_ifs
  · exact ⟨i, i.isLt, rfl⟩
  · refine ⟨n - 1 - i, by omega, ?_⟩
    simp only [Vector.getElem_reverse, Fin.getElem_fin]
    exact getElem_congr_idx (by omega)

/-- Everything the walk needs about one prepared boundary. -/
private theorem prepareBoundary_spec {n : ℕ} (p : TangentPolygon ℝ n) (hp : p.IsCyclicConvex) :
    ∃ V : ℕ → ℝ × ℝ, IsCCW n V ∧ (∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) ∧
      (prepareBoundary p).ret.1 = V 0 ∧ (prepareBoundary p).ret.2.length = n ∧
      (∀ σ (h : σ < (prepareBoundary p).ret.2.length),
        (prepareBoundary p).ret.2[σ] = edgeAt V σ) ∧
      (prepareBoundary p).ret.2.IsRotated (edgeVectors (normalizedBoundary p)) ∧
      (∀ σ, ∃ i : Fin n, V σ = p[i]) ∧ (∀ i : Fin n, ∃ σ, p[i] = V σ) ∧
      (prepareBoundary p).time ≤ 40 * n + 21 := by
  have halt := normalizedBoundary_alt p hp
  have h3 := halt.1
  have hn : 0 < n := by omega
  set r := normalizedBoundary p with hr
  set es := edgeVectors r with hes
  have hlen : es.length = n := by simp [hes, edgeVectors]
  have hne : es ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  obtain ⟨hi, hmin⟩ := firstEdgeIndex_spec es hne
  set i₀ := (firstEdgeIndex es).ret with hi₀
  have hi₀n : i₀ < n := hlen ▸ hi
  have hes_get : ∀ j (hj : j < es.length),
      es[j] = r[(j + 1) % n]'(Nat.mod_lt _ hn) - r[j]'(hlen ▸ hj) := by
    intro j hj
    simp only [hes, edgeVectors, List.getElem_ofFn, Fin.getElem_fin]
    rw [getElem_congr_idx (c := r) (val_finRotate ⟨j, hlen ▸ hj⟩)]
  let V : ℕ → ℝ × ℝ := fun σ ↦ r[(i₀ + σ) % n]'(Nat.mod_lt _ hn)
  have hV : IsCCW n V := isCCW_of_alt halt i₀
  have hret : (prepareBoundary p).ret = (r.toArray[i₀]?.getD 0, es.rotate i₀) := by
    simp [prepareBoundary, hr, hes, hi₀]
  have hrot_get : ∀ σ (h : σ < (es.rotate i₀).length), (es.rotate i₀)[σ] = edgeAt V σ := by
    intro σ h
    rw [List.getElem_rotate, hes_get]
    simp only [edgeAt, V]
    congr 1
    · exact getElem_congr_idx (by rw [hlen, Nat.mod_add_mod]; ring_nf)
    · exact getElem_congr_idx (by rw [hlen, add_comm])
  have hedge0 : edgeAt V 0 = es[i₀] := by
    rw [← hrot_get 0 (by simp [hlen]; omega), List.getElem_rotate]
    simp [hlen, Nat.mod_eq_of_lt hi₀n]
  refine ⟨V, hV, fun σ ↦ ?_, ?_, ?_, ?_, ?_, fun σ ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hedge0, ← hV.edgeAt_mod σ]
    apply hmin
    have hσ : σ % n < (es.rotate i₀).length := by
      rw [List.length_rotate, hlen]
      exact Nat.mod_lt _ hn
    rw [← hrot_get _ hσ]
    exact (List.mem_rotate).1 (List.getElem_mem hσ)
  · rw [hret]
    simp [V, Nat.mod_eq_of_lt hi₀n, hi₀n]
  · rw [hret]
    simp [hlen]
  · intro σ h
    simp only [hret] at h ⊢
    exact hrot_get σ h
  · rw [hret]
    exact ⟨n - i₀, by rw [List.rotate_rotate, Nat.add_sub_cancel' hi₀n.le, ← hlen,
      List.rotate_length]⟩
  · obtain ⟨i, hi⟩ := range_normalizedBoundary p ((i₀ + σ) % n) (Nat.mod_lt _ hn)
    exact ⟨i, hi⟩
  · obtain ⟨σ, hσ, he⟩ := range_normalizedBoundary' p i
    refine ⟨σ + n - i₀, ?_⟩
    rw [he]
    exact getElem_congr_idx (by
      rw [show i₀ + (σ + n - i₀) = σ + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hσ])
  · have ht : (prepareBoundary p).time = 20 * n + 20 + (firstEdgeIndex es).time := by
      simp [prepareBoundary, hr, hes]
    have := firstEdgeIndex_time es
    rw [hlen] at this
    omega

/-! ### Merged edge lists -/

private theorem Merges.eq_of_nil_right {as cs : List (ℝ × ℝ)} (h : Merges as [] cs) : cs = as := by
  cases h <;> rfl

private theorem Merges.eq_of_nil_left {bs cs : List (ℝ × ℝ)} (h : Merges [] bs cs) : cs = bs := by
  cases h <;> rfl

private theorem Merges.mem {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs) :
    ∀ c ∈ cs, c ∈ as ∨ c ∈ bs ∨ ∃ a ∈ as, ∃ b ∈ bs, CoDirected a b ∧ c = a + b := by
  induction h with
  | leftDone bs => exact fun c hc ↦ Or.inr (Or.inl hc)
  | rightDone as => exact fun c hc ↦ Or.inl hc
  | left h tail ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl List.mem_cons_self
    · rcases ih c hc with h1 | h1 | ⟨a', ha', b', hb', hab, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨a', List.mem_cons_of_mem _ ha', b', hb', hab, rfl⟩)
  | right h tail ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr (Or.inl List.mem_cons_self)
    · rcases ih c hc with h1 | h1 | ⟨a', ha', b', hb', hab, rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · exact Or.inr (Or.inr ⟨a', ha', b', List.mem_cons_of_mem _ hb', hab, rfl⟩)
  | both h tail ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, h, rfl⟩)
    · rcases ih c hc with h1 | h1 | ⟨a', ha', b', hb', hab, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · exact Or.inr (Or.inr ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb',
          hab, rfl⟩)

private theorem Merges.forall_earlier {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs) {x : ℝ × ℝ}
    (ha : ∀ a ∈ as, Earlier x a) (hb : ∀ b ∈ bs, Earlier x b) : ∀ c ∈ cs, Earlier x c := by
  intro c hc
  rcases h.mem c hc with h1 | h1 | ⟨a', ha', b', -, hab, rfl⟩
  · exact ha c h1
  · exact hb c h1
  · obtain ⟨r, hr, he⟩ := hab.add_eq
    rw [he, earlier_smul_right hr]
    exact ha a' ha'

private theorem forall_earlier_cons {x b : ℝ × ℝ} {bs : List (ℝ × ℝ)} (hxb : Earlier x b)
    (hbs : (b :: bs).Pairwise Earlier) : ∀ c ∈ b :: bs, Earlier x c := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hxb
  · exact earlier_trans hxb (List.rel_of_pairwise_cons hbs hc)

private theorem Merges.pairwise {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs)
    (ha : as.Pairwise Earlier) (hb : bs.Pairwise Earlier) : cs.Pairwise Earlier := by
  induction h with
  | leftDone bs => exact hb
  | rightDone as => exact ha
  | left hab tail ih =>
    refine List.pairwise_cons.2 ⟨tail.forall_earlier (fun _ h ↦ List.rel_of_pairwise_cons ha h)
      (forall_earlier_cons hab hb), ih ha.of_cons hb⟩
  | right hba tail ih =>
    refine List.pairwise_cons.2 ⟨tail.forall_earlier (forall_earlier_cons hba ha)
      (fun _ h ↦ List.rel_of_pairwise_cons hb h), ih ha hb.of_cons⟩
  | both hab tail ih =>
    refine List.pairwise_cons.2 ⟨?_, ih ha.of_cons hb.of_cons⟩
    obtain ⟨r, hr, he⟩ := hab.add_eq
    rw [he]
    intro c hc
    rw [earlier_smul_left hr]
    refine tail.forall_earlier (fun _ h ↦ List.rel_of_pairwise_cons ha h) (fun b hb' ↦ ?_) c hc
    rw [hab.earlier_left_iff]
    exact List.rel_of_pairwise_cons hb hb'

private theorem Merges.ne_zero {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs)
    (ha : ∀ a ∈ as, a ≠ 0) (hb : ∀ b ∈ bs, b ≠ 0) : ∀ c ∈ cs, c ≠ 0 := by
  intro c hc
  rcases h.mem c hc with h1 | h1 | ⟨a', ha', b', -, hab, rfl⟩
  · exact ha c h1
  · exact hb c h1
  · obtain ⟨r, hr, he⟩ := hab.add_eq
    rw [he, smul_ne_zero_iff]
    exact ⟨hr.ne', ha a' ha'⟩

private theorem Merges.sum_eq {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs) :
    cs.sum = as.sum + bs.sum := by
  induction h with
  | leftDone bs => simp
  | rightDone as => simp
  | left _ _ ih =>
    simp only [List.sum_cons, ih]
    abel
  | right _ _ ih =>
    simp only [List.sum_cons, ih]
    abel
  | both _ _ ih =>
    simp only [List.sum_cons, ih]
    abel

private theorem Merges.length_ge_left {as bs cs : List (ℝ × ℝ)} (h : Merges as bs cs) :
    as.length ≤ cs.length := by
  induction h <;> (try simp only [List.length_nil, List.length_cons] at *) <;> omega

/-! ### Vertices from a start point and edge vectors -/

/-- The vertices visited from `z` along the edge vectors, without the final point. -/
private def vertsFrom : (ℝ × ℝ) → List (ℝ × ℝ) → List (ℝ × ℝ)
  | _, [] => []
  | z, c :: cs => z :: vertsFrom (z + c) cs

private theorem length_vertsFrom (z : ℝ × ℝ) (cs : List (ℝ × ℝ)) :
    (vertsFrom z cs).length = cs.length := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih => simp [vertsFrom, ih]

private theorem getElem_vertsFrom (z : ℝ × ℝ) (cs : List (ℝ × ℝ)) (j : ℕ)
    (hj : j < (vertsFrom z cs).length) : (vertsFrom z cs)[j] = z + (cs.take j).sum := by
  induction cs generalizing z j with
  | nil => simp [vertsFrom] at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [vertsFrom]
    | succ j =>
      simp only [vertsFrom, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih]
      abel

/-! ### The merge walk -/

private theorem walkMergedEdges_time (f : ℕ) :
    ∀ (z : ℝ × ℝ) (as bs : List (ℝ × ℝ)), (walkMergedEdges f z as bs).time ≤ 50 * f + 1 := by
  induction f with
  | zero =>
    intro z as bs
    simp [walkMergedEdges]
  | succ f ih =>
    intro z as bs
    rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩
    · simp [walkMergedEdges]
    · simp only [walkMergedEdges, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have := ih (z + b) [] bs
      omega
    · simp only [walkMergedEdges, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have := ih (z + a) as []
      omega
    · by_cases h1 : Earlier a b
      · simp only [walkMergedEdges, h1, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          ite_true]
        have := ih (z + a) as (b :: bs)
        omega
      · by_cases h2 : Earlier b a
        · simp only [walkMergedEdges, h1, h2, TimeM.time_bind, TimeM.time_tick,
            TimeM.time_pure, ite_true, ite_false]
          have := ih (z + b) (a :: as) bs
          omega
        · simp only [walkMergedEdges, h1, h2, TimeM.time_bind, TimeM.time_tick,
            TimeM.time_pure, ite_false]
          have := ih (z + (a + b)) as bs
          omega

private theorem cross_split (c : ℝ × ℝ) (x y u v : ℝ × ℝ) :
    cross c (x + y - (u + v)) = cross c (x - u) + cross c (y - v) := by
  rw [show x + y - (u + v) = (x - u) + (y - v) by abel, cross_add_right]

/-- The merge walk from vertex `s` of the first boundary and vertex `t` of the second: it lists
the running sums of a merge of the remaining edges, every listed edge supports both boundaries
at its start vertex, and every listed vertex is a sum of vertices. -/
private theorem walk_spec {n m : ℕ} {VP VQ : ℕ → ℝ × ℝ} (hP : IsCCW n VP) (hQ : IsCCW m VQ)
    (hPmin : ∀ σ, ¬Earlier (edgeAt VP σ) (edgeAt VP 0))
    (hQmin : ∀ σ, ¬Earlier (edgeAt VQ σ) (edgeAt VQ 0))
    (ar br : List (ℝ × ℝ)) (har : ar.length = n) (hbr : br.length = m)
    (har' : ∀ σ (h : σ < ar.length), ar[σ] = edgeAt VP σ)
    (hbr' : ∀ τ (h : τ < br.length), br[τ] = edgeAt VQ τ) (f : ℕ) :
    ∀ s t, s ≤ n → t ≤ m → n - s + (m - t) ≤ f →
      (1 ≤ s → t < m → Earlier (edgeAt VP (s - 1)) (edgeAt VQ t)) →
      (1 ≤ t → s < n → Earlier (edgeAt VQ (t - 1)) (edgeAt VP s)) →
      ∃ cs, (walkMergedEdges f (VP s + VQ t) (ar.drop s) (br.drop t)).ret =
          vertsFrom (VP s + VQ t) cs ∧
        Merges (ar.drop s) (br.drop t) cs ∧
        (∀ x ∈ (vertsFrom (VP s + VQ t) cs).zip cs, ∀ a b,
          0 ≤ cross x.2 (VP a + VQ b - x.1)) ∧
        (∀ x ∈ vertsFrom (VP s + VQ t) cs, ∃ a b, x = VP a + VQ b) := by
  have hn := hP.pos
  have hm := hQ.pos
  have hPturn0 : 0 < cross (edgeAt VP (n - 1)) (edgeAt VP 0) := by
    simpa using hP.turn_in 0
  have hQturn0 : 0 < cross (edgeAt VQ (m - 1)) (edgeAt VQ 0) := by
    simpa using hQ.turn_in 0
  have hPprev : ∀ s, 1 ≤ s → edgeAt VP (s + n - 1) = edgeAt VP (s - 1) := by
    intro s hs
    rw [hP.edgeAt_prev, ite_eq_right (by omega)]
  have hQprev : ∀ t, 1 ≤ t → edgeAt VQ (t + m - 1) = edgeAt VQ (t - 1) := by
    intro t ht
    rw [hQ.edgeAt_prev, ite_eq_right (by omega)]
  have hPturn : ∀ s, 1 ≤ s → 0 < cross (edgeAt VP (s - 1)) (edgeAt VP s) := by
    intro s hs
    have := hP.turn (s - 1)
    rwa [Nat.sub_add_cancel hs] at this
  have hQturn : ∀ t, 1 ≤ t → 0 < cross (edgeAt VQ (t - 1)) (edgeAt VQ t) := by
    intro t ht
    have := hQ.turn (t - 1)
    rwa [Nat.sub_add_cancel ht] at this
  -- An edge of the first boundary emitted before the edge at `t` supports the second boundary
  -- at `VQ t`, and symmetrically.
  have hQsupp : ∀ s t, s < n → t < m →
      (1 ≤ t → s < n → Earlier (edgeAt VQ (t - 1)) (edgeAt VP s)) →
      Earlier (edgeAt VP s) (edgeAt VQ t) → ∀ b, 0 ≤ cross (edgeAt VP s) (VQ b - VQ t) := by
    intro s t hs ht hinv h b
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · obtain ⟨h1, h2⟩ := sandwich_wrap_in h (hQ.lower_last hQmin) (hQ.upper_first hQmin)
        hQturn0
      exact hQ.extreme 0 (by simpa using h1) h2 b
    · obtain ⟨h1, h2⟩ := sandwich_mid (hinv ht0 hs) h (hQturn t ht0)
      exact hQ.extreme t (by rwa [hQprev t ht0]) h2 b
  have hPsupp : ∀ s t, s < n → t < m →
      (1 ≤ s → t < m → Earlier (edgeAt VP (s - 1)) (edgeAt VQ t)) →
      Earlier (edgeAt VQ t) (edgeAt VP s) → ∀ a, 0 ≤ cross (edgeAt VQ t) (VP a - VP s) := by
    intro s t hs ht hinv h a
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · obtain ⟨h1, h2⟩ := sandwich_wrap_in h (hP.lower_last hPmin) (hP.upper_first hPmin)
        hPturn0
      exact hP.extreme 0 (by simpa using h1) h2 a
    · obtain ⟨h1, h2⟩ := sandwich_mid (hinv hs0 ht) h (hPturn s hs0)
      exact hP.extreme s (by rwa [hPprev s hs0]) h2 a
  have hPdrop : ∀ s (hs : s < n), ar.drop s = edgeAt VP s :: ar.drop (s + 1) := by
    intro s hs
    rw [List.drop_eq_getElem_cons (by omega), har']
  have hQdrop : ∀ t (ht : t < m), br.drop t = edgeAt VQ t :: br.drop (t + 1) := by
    intro t ht
    rw [List.drop_eq_getElem_cons (by omega), hbr']
  have hPstep : ∀ s t, VP s + VQ t + edgeAt VP s = VP (s + 1) + VQ t := by
    intro s t
    unfold edgeAt
    abel
  have hQstep : ∀ s t, VP s + VQ t + edgeAt VQ t = VP s + VQ (t + 1) := by
    intro s t
    unfold edgeAt
    abel
  induction f with
  | zero =>
    intro s t hs ht hf _ _
    have hs' : s = n := by omega
    have ht' : t = m := by omega
    subst hs' ht'
    refine ⟨[], ?_, ?_, by simp [vertsFrom], by simp [vertsFrom]⟩
    · simp [walkMergedEdges, vertsFrom]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      exact Merges.leftDone []
  | succ f ih =>
    intro s t hs ht hf hinv1 hinv2
    rcases Nat.lt_or_ge s n with hsn | hsn <;> rcases Nat.lt_or_ge t m with htm | htm
    · -- both boundaries have edges left
      rw [hPdrop s hsn, hQdrop t htm]
      have ha0 := hP.edgeAt_ne s
      have hb0 := hQ.edgeAt_ne t
      by_cases h1 : Earlier (edgeAt VP s) (edgeAt VQ t)
      · obtain ⟨cs, hw, hM, hG, hV⟩ := ih (s + 1) t (by omega) ht (by omega)
          (fun _ _ ↦ h1)
          (fun ht1 hs1 ↦ earlier_trans (hinv2 ht1 hsn) (hP.sorted hPmin (by omega) hs1))
        refine ⟨edgeAt VP s :: cs, ?_, Merges.left h1 (by rwa [hQdrop t htm] at hM), ?_, ?_⟩
        · simp only [walkMergedEdges, h1, TimeM.ret_bind, TimeM.ret_pure, ite_true, vertsFrom]
          rw [hPstep, ← hQdrop t htm, hw]
        · intro x hx a b
          simp only [vertsFrom, List.zip_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [cross_split]
            exact add_nonneg (hP.weak s a) (hQsupp s t hsn htm hinv2 h1 b)
          · rw [hPstep] at hx
            exact hG x hx a b
        · intro x hx
          simp only [vertsFrom, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨s, t, rfl⟩
          · rw [hPstep] at hx
            exact hV x hx
      · by_cases h2 : Earlier (edgeAt VQ t) (edgeAt VP s)
        · obtain ⟨cs, hw, hM, hG, hV⟩ := ih s (t + 1) hs (by omega) (by omega)
            (fun hs1 ht1 ↦ earlier_trans (hinv1 hs1 htm) (hQ.sorted hQmin (by omega) ht1))
            (fun _ _ ↦ h2)
          refine ⟨edgeAt VQ t :: cs, ?_, Merges.right h2 (by rwa [hPdrop s hsn] at hM), ?_, ?_⟩
          · simp only [walkMergedEdges, h1, h2, TimeM.ret_bind, TimeM.ret_pure, ite_true,
              ite_false, vertsFrom]
            rw [hQstep, ← hPdrop s hsn, hw]
          · intro x hx a b
            simp only [vertsFrom, List.zip_cons_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [cross_split]
              exact add_nonneg (hPsupp s t hsn htm hinv1 h2 a) (hQ.weak t b)
            · rw [hQstep] at hx
              exact hG x hx a b
          · intro x hx
            simp only [vertsFrom, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨s, t, rfl⟩
            · rw [hQstep] at hx
              exact hV x hx
        · have hcd := coDirected_of_not_earlier ha0 hb0 h1 h2
          obtain ⟨cs, hw, hM, hG, hV⟩ := ih (s + 1) (t + 1) (by omega) (by omega) (by omega)
            (fun _ ht1 ↦ hcd.earlier_left_iff.2 (hQ.sorted hQmin (by omega) ht1))
            (fun _ hs1 ↦ hcd.symm.earlier_left_iff.2 (hP.sorted hPmin (by omega) hs1))
          have hz : VP s + VQ t + (edgeAt VP s + edgeAt VQ t) = VP (s + 1) + VQ (t + 1) := by
            unfold edgeAt
            abel
          refine ⟨(edgeAt VP s + edgeAt VQ t) :: cs, ?_, Merges.both hcd hM, ?_, ?_⟩
          · simp only [walkMergedEdges, h1, h2, TimeM.ret_bind, TimeM.ret_pure, ite_false,
              vertsFrom]
            rw [hz, hw]
          · intro x hx a b
            simp only [vertsFrom, List.zip_cons_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [cross_split]
              obtain ⟨r, hr, he⟩ := hcd.add_eq
              obtain ⟨r', hr', he'⟩ := (by
                obtain ⟨r, hr, he⟩ := hcd.symm.add_eq
                exact ⟨r, hr, by rw [add_comm]; exact he⟩ :
                ∃ r : ℝ, 0 < r ∧ edgeAt VP s + edgeAt VQ t = r • edgeAt VQ t)
              refine add_nonneg ?_ ?_
              · rw [he, cross_smul_left]
                exact mul_nonneg hr.le (hP.weak s a)
              · rw [he', cross_smul_left]
                exact mul_nonneg hr'.le (hQ.weak t b)
            · rw [hz] at hx
              exact hG x hx a b
          · intro x hx
            simp only [vertsFrom, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨s, t, rfl⟩
            · rw [hz] at hx
              exact hV x hx
    · -- only the first boundary has edges left
      have htm' : t = m := by omega
      subst htm'
      rw [hPdrop s hsn, List.drop_eq_nil_of_le (show br.length ≤ t by omega)]
      obtain ⟨cs, hw, hM, hG, hV⟩ := ih (s + 1) t (by omega) le_rfl (by omega)
        (fun _ h ↦ absurd h (lt_irrefl _))
        (fun ht1 hs1 ↦ earlier_trans (hinv2 ht1 hsn) (hP.sorted hPmin (by omega) hs1))
      rw [List.drop_eq_nil_of_le (show br.length ≤ t by omega)] at hM hw
      have hcs := hM.eq_of_nil_right
      refine ⟨edgeAt VP s :: cs, ?_, by rw [hcs]; exact Merges.rightDone _, ?_, ?_⟩
      · simp only [walkMergedEdges, TimeM.ret_bind, TimeM.ret_pure, vertsFrom]
        rw [hPstep, hw]
      · intro x hx a b
        simp only [vertsFrom, List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [cross_split]
          refine add_nonneg (hP.weak s a) ?_
          obtain ⟨h1, h2⟩ := sandwich_wrap_out (hinv2 (by omega) hsn) (hQ.lower_last hQmin)
            (hQ.upper_first hQmin) hQturn0
          have h1' : 0 ≤ cross (edgeAt VQ (t + t - 1)) (edgeAt VP s) := by
            rw [hQprev t (by omega)]
            exact h1
          have hQt : edgeAt VQ t = edgeAt VQ 0 := by simpa using hQ.edgeAt_add_n 0
          have h2' : 0 ≤ cross (edgeAt VP s) (edgeAt VQ t) := by
            rw [hQt]
            exact h2
          exact hQ.extreme t h1' h2' b
        · rw [hPstep] at hx
          exact hG x hx a b
      · intro x hx
        simp only [vertsFrom, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨s, t, rfl⟩
        · rw [hPstep] at hx
          exact hV x hx
    · -- only the second boundary has edges left
      have hsn' : s = n := by omega
      subst hsn'
      rw [hQdrop t htm, List.drop_eq_nil_of_le (show ar.length ≤ s by omega)]
      obtain ⟨cs, hw, hM, hG, hV⟩ := ih s (t + 1) le_rfl (by omega) (by omega)
        (fun hs1 ht1 ↦ earlier_trans (hinv1 hs1 htm) (hQ.sorted hQmin (by omega) ht1))
        (fun _ h ↦ absurd h (lt_irrefl _))
      rw [List.drop_eq_nil_of_le (show ar.length ≤ s by omega)] at hM hw
      have hcs := hM.eq_of_nil_left
      refine ⟨edgeAt VQ t :: cs, ?_, by rw [hcs]; exact Merges.leftDone _, ?_, ?_⟩
      · simp only [walkMergedEdges, TimeM.ret_bind, TimeM.ret_pure, vertsFrom]
        rw [hQstep, hw]
      · intro x hx a b
        simp only [vertsFrom, List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [cross_split]
          refine add_nonneg ?_ (hQ.weak t b)
          obtain ⟨h1, h2⟩ := sandwich_wrap_out (hinv1 (by omega) htm) (hP.lower_last hPmin)
            (hP.upper_first hPmin) hPturn0
          have h1' : 0 ≤ cross (edgeAt VP (s + s - 1)) (edgeAt VQ t) := by
            rw [hPprev s (by omega)]
            exact h1
          have hPs : edgeAt VP s = edgeAt VP 0 := by simpa using hP.edgeAt_add_n 0
          have h2' : 0 ≤ cross (edgeAt VQ t) (edgeAt VP s) := by
            rw [hPs]
            exact h2
          exact hP.extreme s h1' h2' a
        · rw [hQstep] at hx
          exact hG x hx a b
      · intro x hx
        simp only [vertsFrom, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨s, t, rfl⟩
        · rw [hQstep] at hx
          exact hV x hx
    · -- both boundaries are exhausted
      have hs' : s = n := by omega
      have ht' : t = m := by omega
      subst hs' ht'
      refine ⟨[], ?_, ?_, by simp [vertsFrom], by simp [vertsFrom]⟩
      · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        simp [walkMergedEdges, vertsFrom]
      · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        exact Merges.leftDone []

/-! ### Angularly sorted closed edge sequences bound strictly convex polygons -/

/-- Edge vectors with increasing angles and zero sum: every vertex other than the endpoints of
edge `i` is strictly left of it. -/
private theorem sorted_cross_pos (c : ℕ → ℝ × ℝ) (k : ℕ)
    (hsort : ∀ i j, i < j → j < k → Earlier (c i) (c j)) (hne : ∀ l < k, c l ≠ 0)
    (hsum : ∑ l ∈ Finset.range k, c l = 0) {i j : ℕ} (hi : i < k) (hj : j < k) (hji : j ≠ i)
    (hjn : j ≠ (i + 1) % k) :
    0 < cross (c i) (∑ l ∈ Finset.range j, c l - ∑ l ∈ Finset.range i, c l) := by
  rw [cross_sub_right, cross_sum_right, cross_sum_right]
  set t : ℕ → ℝ := fun l ↦ cross (c i) (c l) with ht
  have hti : t i = 0 := cross_self' _
  have htot : ∑ l ∈ Finset.range k, t l = 0 := by
    simp only [ht]
    rw [← cross_sum_right, hsum, cross_zero_right]
  have hsplit : ∀ a b, a ≤ b →
      ∑ l ∈ Finset.range b, t l = ∑ l ∈ Finset.range a, t l + ∑ l ∈ Finset.Ico a b, t l :=
    fun a b hab ↦ (Finset.sum_range_add_sum_Ico t hab).symm
  have hsplit' : ∀ a b, a < b →
      ∑ l ∈ Finset.Ico a b, t l = t a + ∑ l ∈ Finset.Ico (a + 1) b, t l :=
    fun a b hab ↦ Finset.sum_eq_sum_Ico_succ_bot hab t
  have hj2 : i < j → i + 2 ≤ j := by
    intro hij
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h] at hjn
      omega
    · omega
  by_cases hu : upper (c i)
  · have S1' : ∀ l < i, t l < 0 := by
      intro l hl
      have he := hsort l i hl hi
      have hpos := cross_pos_of_earlier he (iff_of_true (upper_of_earlier he hu) hu)
      simp only [ht]
      rw [cross_swap]
      linarith
    have S1 : ∀ l l', i < l → l < l' → l' < k → t l ≤ 0 → t l' < 0 := by
      intro l l' hil hll' hl' htl
      have he1 := hsort i l hil (by omega)
      have hl_not : ¬upper (c l) := fun h ↦ by
        have := cross_pos_of_earlier he1 (iff_of_true hu h)
        simp only [ht] at htl
        linarith
      have he2 := hsort l l' hll' hl'
      have hl'_not : ¬upper (c l') := fun h ↦ hl_not (upper_of_earlier he2 h)
      exact cross_neg_of_upper_lower hu (upper_neg_of_not (hne l (by omega)) hl_not)
        (upper_neg_of_not (hne l' hl') hl'_not)
        (cross_pos_of_earlier he2 (iff_of_false hl_not hl'_not)) htl
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have e1 := hsplit j i hlt.le
      have := Finset.sum_neg (fun l hl ↦ S1' l (Finset.mem_Ico.1 hl).2)
        (Finset.nonempty_Ico.2 hlt)
      linarith
    · have hj2' := hj2 hgt
      have e1 := hsplit i j hgt.le
      have e2 := hsplit' i j hgt
      by_cases hall : ∀ l ∈ Finset.Ico (i + 1) j, 0 < t l
      · have := Finset.sum_pos hall (Finset.nonempty_Ico.2 (by omega))
        linarith
      · push Not at hall
        obtain ⟨l₀, hl₀, htl₀⟩ := hall
        have hl₀' := Finset.mem_Ico.1 hl₀
        have hneg : ∑ l ∈ Finset.Ico j k, t l < 0 :=
          Finset.sum_neg (fun l hl ↦ S1 l₀ l (by omega)
            (by have := (Finset.mem_Ico.1 hl).1; omega) (Finset.mem_Ico.1 hl).2 htl₀)
            (Finset.nonempty_Ico.2 hj)
        have hpre : ∑ l ∈ Finset.range i, t l ≤ 0 :=
          Finset.sum_nonpos (fun l hl ↦ (S1' l (Finset.mem_range.1 hl)).le)
        have e3 := hsplit j k hj.le
        linarith
  · have hlow := upper_neg_of_not (hne i hi) hu
    have S2' : ∀ l, i < l → l < k → 0 < t l := by
      intro l hil hl
      have he := hsort i l hil hl
      have hl_not : ¬upper (c l) := fun h ↦ hu (upper_of_earlier he h)
      exact cross_pos_of_earlier he (iff_of_false hu hl_not)
    have S2 : ∀ l l', l < l' → l' < i → t l ≤ 0 → t l' < 0 := by
      intro l l' hll' hl'i htl
      have he := hsort l' i hl'i hi
      by_cases hl'u : upper (c l')
      · have he2 := hsort l l' hll' (by omega)
        have hlu := upper_of_earlier he2 hl'u
        have hcross := cross_pos_of_earlier he2 (iff_of_true hlu hl'u)
        have := cross_neg_of_upper_lower (u := -c i) (a := -c l) (b := -c l') hlow
          (by rwa [neg_neg]) (by rwa [neg_neg]) (by rwa [cross_neg_neg])
          (by rw [cross_neg_neg]; exact htl)
        rwa [cross_neg_neg] at this
      · have := cross_pos_of_earlier he (iff_of_false hl'u hu)
        simp only [ht]
        rw [cross_swap]
        linarith
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have e1 := hsplit j i hlt.le
      by_cases hex : ∃ l₀ < j, t l₀ ≤ 0
      · obtain ⟨l₀, hl₀, htl₀⟩ := hex
        have := Finset.sum_neg (fun l hl ↦ S2 l₀ l (by have := (Finset.mem_Ico.1 hl).1; omega)
          (Finset.mem_Ico.1 hl).2 htl₀) (Finset.nonempty_Ico.2 hlt)
        linarith
      · push Not at hex
        have e2 := hsplit i k hi.le
        have e3 := hsplit' i k hi
        have hpost : 0 ≤ ∑ l ∈ Finset.Ico (i + 1) k, t l :=
          Finset.sum_nonneg (fun l hl ↦ (S2' l (by have := (Finset.mem_Ico.1 hl).1; omega)
            (Finset.mem_Ico.1 hl).2).le)
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · have hik : i + 1 < k := by
            by_contra h
            have h' : i + 1 = k := by omega
            rw [h', Nat.mod_self] at hjn
            exact hjn hj0
          have hpost' : 0 < ∑ l ∈ Finset.Ico (i + 1) k, t l :=
            Finset.sum_pos (fun l hl ↦ S2' l (by have := (Finset.mem_Ico.1 hl).1; omega)
              (Finset.mem_Ico.1 hl).2) (Finset.nonempty_Ico.2 hik)
          subst hj0
          simp only [Finset.range_zero, Finset.sum_empty] at e1 ⊢
          linarith
        · have hpre : 0 < ∑ l ∈ Finset.range j, t l :=
            Finset.sum_pos (fun l hl ↦ hex l (Finset.mem_range.1 hl))
              ⟨0, Finset.mem_range.2 hj0⟩
          linarith
    · have hj2' := hj2 hgt
      have e1 := hsplit i j hgt.le
      have e2 := hsplit' i j hgt
      have := Finset.sum_pos (fun l hl ↦ S2' l (by have := (Finset.mem_Ico.1 hl).1; omega)
        (by have := (Finset.mem_Ico.1 hl).2; omega)) (Finset.nonempty_Ico.2 (by omega : i + 1 < j))
      linarith

/-! ### A point left of every edge of a convex polygon lies in its hull -/

/-- Fan triangulation from the first vertex: a point weakly left of every edge of a strictly
convex counterclockwise polygon lies in one triangle of the fan. -/
private theorem mem_convexHull_of_forall_left {k : ℕ} (Z : ℕ → ℝ × ℝ) (hk : 3 ≤ k)
    (hconv : ∀ i j, i < k → j < k → j ≠ i → j ≠ (i + 1) % k →
      0 < cross (Z ((i + 1) % k) - Z i) (Z j - Z i))
    (x : ℝ × ℝ) (hx : ∀ l < k, 0 ≤ cross (Z ((l + 1) % k) - Z l) (x - Z l)) :
    x ∈ convexHull ℝ (Set.range fun j : Fin k ↦ Z j) := by
  classical
  set g : ℕ → ℝ := fun j ↦ cross (Z j - Z 0) (x - Z 0) with hg
  have hg1 : 0 ≤ g 1 := by
    have := hx 0 (by omega)
    rwa [Nat.mod_eq_of_lt (by omega : 0 + 1 < k)] at this
  have hglast : g (k - 1) ≤ 0 := by
    have := hx (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self] at this
    have e : cross (Z 0 - Z (k - 1)) (x - Z (k - 1)) = -g (k - 1) := by
      simp only [hg, cross, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  have hex : ∃ J, 1 ≤ J ∧ g (J + 1) ≤ 0 :=
    ⟨k - 2, by omega, by rwa [show k - 2 + 1 = k - 1 by omega]⟩
  have hJ : 1 ≤ Nat.find hex ∧ g (Nat.find hex + 1) ≤ 0 := Nat.find_spec hex
  have hJk : Nat.find hex ≤ k - 2 :=
    Nat.find_min' hex ⟨by omega, by rwa [show k - 2 + 1 = k - 1 by omega]⟩
  set J := Nat.find hex with hJdef
  have hgJ : 0 ≤ g J := by
    rcases Nat.lt_or_ge J 2 with h | h
    · rw [show J = 1 by omega]
      exact hg1
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      have := hmin (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.le
  have hJ1 : (J + 1) % k = J + 1 := Nat.mod_eq_of_lt (by omega)
  have htri : 0 < cross (Z J - Z 0) (Z (J + 1) - Z 0) := by
    have := hconv J 0 (by omega) (by omega) (by omega) (by rw [hJ1]; omega)
    rw [hJ1] at this
    have e : cross (Z (J + 1) - Z J) (Z 0 - Z J) = cross (Z J - Z 0) (Z (J + 1) - Z 0) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  have h2 : 0 ≤ cross (Z (J + 1) - Z J) (x - Z J) := by
    have := hx J (by omega)
    rwa [hJ1] at this
  have h3 : 0 ≤ cross (Z 0 - Z (J + 1)) (x - Z (J + 1)) := by
    have e : cross (Z 0 - Z (J + 1)) (x - Z (J + 1)) = -g (J + 1) := by
      simp only [hg, cross, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith [hJ.2]
  have hmem := (triangle_mem_iff_edge_signs (Z 0) (Z J) (Z (J + 1)) x htri).1.2 ⟨hgJ, h2, h3⟩
  refine convexHull_mono ?_ hmem
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨J, by omega⟩, rfl⟩
  · exact ⟨⟨J + 1, by omega⟩, rfl⟩

/-! ### The output polygon -/

private theorem sum_take_eq (cr : List (ℝ × ℝ)) (j : ℕ) :
    (cr.take j).sum = ∑ l ∈ Finset.range j, cr.getD l 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.lt_or_ge j cr.length with h | h
    · rw [List.sum_take_succ _ _ h, List.getElem_eq_getD (h := h) 0]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le h,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none, add_zero]

/-- The vertex list of the output as a polygon, with its orientation, edges and hull. -/
private theorem output_spec (z : ℝ × ℝ) (cr : List (ℝ × ℝ)) (hk : 3 ≤ cr.length)
    (hsort : cr.Pairwise Earlier) (hne : ∀ c ∈ cr, c ≠ 0) (hsum : cr.sum = 0) :
    ∃ out : TangentPolygon ℝ cr.length, out.toList = vertsFrom z cr ∧ Counterclockwise out ∧
      edgeVectors out = cr ∧
      (∀ x, (∀ l (hl : l < cr.length), 0 ≤ cross cr[l] (x - (z + (cr.take l).sum))) →
        x ∈ carrier out) ∧
      ∀ l (hl : l < cr.length), out[l] = z + (cr.take l).sum := by
  set k := cr.length with hkdef
  let out : TangentPolygon ℝ k := ⟨(vertsFrom z cr).toArray, by simp [length_vertsFrom, hkdef]⟩
  have hout : ∀ l (hl : l < k), out[l] = z + (cr.take l).sum := by
    intro l hl
    simp only [out, Vector.getElem_mk, List.getElem_toArray]
    exact getElem_vertsFrom z cr l (by rw [length_vertsFrom]; exact hl)
  set Z : ℕ → ℝ × ℝ := fun j ↦ z + (cr.take j).sum with hZ
  set c : ℕ → ℝ × ℝ := fun l ↦ cr.getD l 0 with hc
  have hcget : ∀ l (hl : l < k), cr[l] = c l := fun _ _ ↦ List.getElem_eq_getD 0
  have hZsum : ∀ j, Z j = z + ∑ l ∈ Finset.range j, c l := fun j ↦ by
    simp only [hZ, hc, sum_take_eq]
  have hcsum : ∑ l ∈ Finset.range k, c l = 0 := by
    rw [← sum_take_eq, List.take_of_length_le le_rfl, hsum]
  have hsort' : ∀ i j, i < j → j < k → Earlier (c i) (c j) := by
    intro i j hij hj
    rw [← hcget i (by omega), ← hcget j hj]
    exact List.pairwise_iff_getElem.1 hsort i j (by omega) hj hij
  have hne' : ∀ l < k, c l ≠ 0 := fun l hl ↦ by
    rw [← hcget l hl]
    exact hne _ (List.getElem_mem hl)
  have hedge : ∀ j (hj : j < k), Z ((j + 1) % k) - Z j = c j := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h, hZsum, hZsum, Finset.sum_range_succ]
      abel
    · have hj' : j + 1 = k := by omega
      rw [hj', Nat.mod_self, hZsum, hZsum]
      have := hcsum
      rw [← hj', Finset.sum_range_succ] at this
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [eq_neg_of_add_eq_zero_left this]
      abel
  have hconv : ∀ i j, i < k → j < k → j ≠ i → j ≠ (i + 1) % k →
      0 < cross (Z ((i + 1) % k) - Z i) (Z j - Z i) := by
    intro i j hi hj h1 h2
    rw [hedge i hi, hZsum, hZsum, add_sub_add_left_eq_sub]
    exact sorted_cross_pos c k hsort' hne' hcsum hi hj h1 h2
  have halt : CCWAlt out := by
    refine ⟨hk, fun i j he ↦ ?_, fun σ τ hσ hτ h1 h2 ↦ ?_⟩
    · simp only [Fin.getElem_fin] at he
      rw [hout i i.isLt, hout j j.isLt] at he
      by_contra hij
      have hij' : (j : ℕ) ≠ i := fun h ↦ hij (Fin.ext h.symm)
      by_cases hn : (j : ℕ) = (i + 1) % k
      · have := hedge i i.isLt
        rw [← hn] at this
        exact hne' i i.isLt (by rw [← this]; simp only [hZ]; rw [← he, sub_self])
      · have := hconv i j i.isLt j.isLt hij' hn
        simp only [hZ] at this
        rw [← he, sub_self, cross_zero_right] at this
        exact lt_irrefl _ this
    · rw [direction_eq_neg_cross, neg_lt_zero, hout, hout, hout]
      exact hconv σ τ hσ hτ h1 h2
  refine ⟨out, ?_, counterclockwise_of_alt halt, ?_, fun x hx ↦ ?_, hout⟩
  · simp [out]
  · apply List.ext_getElem
    · simp [edgeVectors]
    · intro j h1 h2
      simp only [edgeVectors, List.getElem_ofFn, Fin.getElem_fin]
      rw [getElem_congr_idx (c := out)
        (val_finRotate ⟨j, by simpa [edgeVectors] using h1⟩), hout, hout, hcget j h2]
      exact hedge j h2
  · have hmem := mem_convexHull_of_forall_left Z hk hconv x (fun l hl ↦ by
      rw [hedge l hl, ← hcget l hl]
      exact hx l hl)
    unfold carrier
    convert hmem using 3
    funext j
    simp only [Fin.getElem_fin, hZ]
    exact hout j j.isLt

private theorem sum_eq_zero_of_edges {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (ar : List (ℝ × ℝ))
    (hlen : ar.length = n) (hget : ∀ σ (hσ : σ < ar.length), ar[σ] = edgeAt V σ) :
    ar.sum = 0 := by
  rw [← List.take_of_length_le (le_of_eq hlen), sum_take_eq, ← h.sum_edgeAt]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ' : σ < ar.length := hlen ▸ Finset.mem_range.1 hσ
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hσ', Option.getD_some, hget]

private theorem pairwise_of_edges {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V)
    (hmin : ∀ σ, ¬Earlier (edgeAt V σ) (edgeAt V 0)) (ar : List (ℝ × ℝ))
    (hlen : ar.length = n) (hget : ∀ σ (hσ : σ < ar.length), ar[σ] = edgeAt V σ) :
    ar.Pairwise Earlier := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij ↦ ?_
  rw [hget, hget]
  exact h.sorted hmin hij (hlen ▸ hj)

private theorem ne_zero_of_edges {n : ℕ} {V : ℕ → ℝ × ℝ} (h : IsCCW n V) (ar : List (ℝ × ℝ))
    (hget : ∀ σ (hσ : σ < ar.length), ar[σ] = edgeAt V σ) : ∀ a ∈ ar, a ≠ 0 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [hget]
  exact h.edgeAt_ne i

/-- **Minkowski sums and their linear-time polygon construction.** Pointwise addition is the
set of pairwise vector sums; its maximizers of any continuous linear functional are the sums
of the two maximizing sets, including entire supporting edges. The uniform algorithm
`minkowskiBoundary` returns the boundary of the sum of two convex polygons, with at most
`n + m` edges, by merging directed edges cyclically and adding co-directed pairs.

Inputs list the distinct extreme vertices of a nondegenerate convex polygon in either cyclic
orientation, with at least three vertices and no redundant collinear vertices. Reversal
normalizes the orientation. Costs use exact real arithmetic with the elementary operation
budgets documented above; one constant bounds the work for every input size and coordinate.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 34, “Computing the Minkowski Sum of Convex Polygons”, Observation and Claim,
pp. 200–201, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
-/
theorem minkowskiConvexPolygons_spec :
    (∀ (A B : Set (ℝ × ℝ)) (z : ℝ × ℝ),
      z ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z) ∧
    (∀ (A B : Set (ℝ × ℝ)) (f : (ℝ × ℝ) →L[ℝ] ℝ),
      f.toExposed (A + B) = f.toExposed A + f.toExposed B) ∧
    ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ) (p : TangentPolygon ℝ n) (q : TangentPolygon ℝ m),
      p.IsCyclicConvex → q.IsCyclicConvex →
      ∃ (k : ℕ) (out : TangentPolygon ℝ k),
        (minkowskiBoundary p q).ret = out.toList ∧
          Counterclockwise out ∧ carrier out = carrier p + carrier q ∧
          Convex ℝ (carrier out) ∧
          Counterclockwise (normalizedBoundary p) ∧ Counterclockwise (normalizedBoundary q) ∧
          CyclicEdgeMerge (edgeVectors (normalizedBoundary p))
            (edgeVectors (normalizedBoundary q)) (edgeVectors out) ∧
          k ≤ n + m ∧ (minkowskiBoundary p q).time ≤ C * (n + m) := by
  refine ⟨fun A B z ↦ Set.mem_add, fun A B f ↦ f.toExposed_add A B, 100, by norm_num, ?_⟩
  intro n m p q hp hq
  obtain ⟨VP, hP, hPmin, hP1, hPlen, hPget, hProt, hPin, hPcov, hPtime⟩ :=
    prepareBoundary_spec p hp
  obtain ⟨VQ, hQ, hQmin, hQ1, hQlen, hQget, hQrot, hQin, hQcov, hQtime⟩ :=
    prepareBoundary_spec q hq
  have hn := hP.three_le
  have hm := hQ.three_le
  set ar := (prepareBoundary p).ret.2 with har
  set br := (prepareBoundary q).ret.2 with hbr
  obtain ⟨cr, hwalk, hmerge, hgood, hmem⟩ := walk_spec hP hQ hPmin hQmin ar br hPlen hQlen
    hPget hQget (n + m) 0 0 (by omega) (by omega) (by omega)
    (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
  simp only [List.drop_zero] at hwalk hmerge
  have harsort := pairwise_of_edges hP hPmin ar hPlen hPget
  have hbrsort := pairwise_of_edges hQ hQmin br hQlen hQget
  have hcrsum : cr.sum = 0 := by
    rw [hmerge.sum_eq, sum_eq_zero_of_edges hP ar hPlen hPget,
      sum_eq_zero_of_edges hQ br hQlen hQget, add_zero]
  have hcrlen : 3 ≤ cr.length := le_trans (by omega) hmerge.length_ge_left
  obtain ⟨out, hout1, hccw, hedges, hhull, hget⟩ := output_spec (VP 0 + VQ 0) cr hcrlen
    (hmerge.pairwise harsort hbrsort)
    (hmerge.ne_zero (ne_zero_of_edges hP ar hPget) (ne_zero_of_edges hQ br hQget)) hcrsum
  have hverts : ∀ l (hl : l < cr.length),
      (vertsFrom (VP 0 + VQ 0) cr)[l]'(by rw [length_vertsFrom]; exact hl) =
        VP 0 + VQ 0 + (cr.take l).sum :=
    fun l hl ↦ getElem_vertsFrom _ _ _ _
  refine ⟨cr.length, out, ?_, hccw, ?_, convex_convexHull ℝ _,
    counterclockwise_of_alt (normalizedBoundary_alt p hp),
    counterclockwise_of_alt (normalizedBoundary_alt q hq),
    ⟨ar, br, edgeVectors out, hProt, hQrot, List.IsRotated.refl _, harsort, hbrsort,
      by rw [hedges]; exact hmerge⟩, ?_, ?_⟩
  · have h : (minkowskiBoundary p q).ret = (walkMergedEdges (n + m)
        ((prepareBoundary p).ret.1 + (prepareBoundary q).ret.1) ar br).ret := by
      simp [minkowskiBoundary, har, hbr]
    rw [h, hP1, hQ1, hwalk, hout1]
  · unfold carrier
    rw [← convexHull_add]
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨j, rfl⟩
      apply subset_convexHull
      have hj : (j : ℕ) < (vertsFrom (VP 0 + VQ 0) cr).length := by
        rw [length_vertsFrom]
        exact j.isLt
      obtain ⟨a, b, hab⟩ := hmem _ (List.getElem_mem hj)
      obtain ⟨i, hi⟩ := hPin a
      obtain ⟨i', hi'⟩ := hQin b
      refine Set.mem_add.2 ⟨p[i], ⟨i, rfl⟩, q[i'], ⟨i', rfl⟩, ?_⟩
      change p[i] + q[i'] = out[j]
      rw [← hi, ← hi', ← hab, Fin.getElem_fin, hget j j.isLt, hverts j j.isLt]
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := hPcov i
      obtain ⟨τ, hτ⟩ := hQcov i'
      refine hhull _ fun l hl ↦ ?_
      have hzl : l < ((vertsFrom (VP 0 + VQ 0) cr).zip cr).length := by
        simp [length_vertsFrom, hl]
      have := hgood _ (List.getElem_mem hzl) σ τ
      rw [List.getElem_zip] at this
      simp only at this
      rw [hverts l hl] at this
      simp only [hσ, hτ]
      exact this
  · have := hmerge.length_le
    rw [hPlen, hQlen] at this
    exact this
  · have h : (minkowskiBoundary p q).time = (prepareBoundary p).time +
        ((prepareBoundary q).time + (2 + (walkMergedEdges (n + m)
          ((prepareBoundary p).ret.1 + (prepareBoundary q).ret.1) ar br).time)) := by
      simp [minkowskiBoundary, har, hbr]
    have hw := walkMergedEdges_time (n + m)
      ((prepareBoundary p).ret.1 + (prepareBoundary q).ret.1) ar br
    rw [h]
    omega

end Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons
