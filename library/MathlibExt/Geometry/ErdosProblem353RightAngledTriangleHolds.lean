/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/353.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Geometry.TwoD
import Mathlib.MeasureTheory.Function.Jacobian
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# Right-angled triangles of area one

Every measurable subset of the Euclidean plane of infinite measure contains the vertices
of a right-angled triangle of area one. `IsRightAngled` asks the three vertices to be pairwise
distinct, which here also follows from the area being one.

Sources:
- T. F. Bloom, Erdős Problems, Problem #353. https://www.erdosproblems.com/353
- J. Koizumi, Isosceles trapezoids of unit area with vertices in sets of infinite planar measure,
  Proc. Amer. Math. Soc. 153 (2025), 4753–4758. https://arxiv.org/abs/2501.01914

Source record `FC-ErdosProblem353`, ported from FormalConjectures `ErdosProblems/353.lean`.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ErdosProblem353Wanted

open Metric Set
open scoped NNReal

/-- Infinite-measure sets contain area-1 right-angled triangles. -/
def rightAngledTriangle : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      IsRightAngled a b c ∧
      volume (convexHull ℝ {a, b, c}) = 1

private lemma volume_triangle_of_inner_eq_zero {a b c : ℝ²} (h : inner ℝ (b - a) (c - a) = 0)
    (hlegs : ‖b - a‖ * ‖c - a‖ = 2) : volume (convexHull ℝ ({a, b, c} : Set ℝ²)) = 1 := by
  rw [← ENNReal.toReal_eq_one_iff, toReal_volume_convexHull_triangle]
  generalize b - a = u at *
  generalize c - a = v at *
  have hu := EuclideanSpace.real_norm_sq_eq u
  have hv := EuclideanSpace.real_norm_sq_eq v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h hu hv
  have hsq : |u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0| ^ 2 = 2 ^ 2 := by
    rw [sq_abs]
    linear_combination (‖u‖ * ‖v‖ + 2) * hlegs - ‖v‖ ^ 2 * hu
      - (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * hv - (v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1) * h
  rw [(sq_eq_sq₀ (abs_nonneg _) zero_le_two).1 hsq, div_self two_ne_zero]

/-- The point at distance `2 / ‖x - c‖` from `x` in the direction of `x - c` rotated by `π / 2`. -/
private noncomputable def legEnd (c x : ℝ²) : ℝ² :=
  x + (positiveOrientation : Orientation ℝ ℝ² (Fin 2)).rightAngleRotation
    ((√2 / ‖x - c‖) ^ 2 • (x - c))

private lemma norm_legEnd_sub (c x : ℝ²) : ‖legEnd c x - x‖ = 2 / ‖x - c‖ := by
  rw [legEnd, add_sub_cancel_left, LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt zero_le_two, sq, ← div_div,
    div_mul_cancel_of_imp fun h ↦ by rw [h, div_zero]]

private lemma legEnd_triangle {c x : ℝ²} (hx : x ≠ c) :
    IsRightAngled x (legEnd c x) c ∧
      volume (convexHull ℝ ({x, legEnd c x, c} : Set ℝ²)) = 1 := by
  have hinner : inner ℝ (legEnd c x - x) (c - x) = 0 := by
    rw [legEnd, add_sub_cancel_left, map_smul, real_inner_smul_left, ← neg_sub x c,
      inner_neg_right, Orientation.inner_rightAngleRotation_self, neg_zero, mul_zero]
  have hlegs : ‖legEnd c x - x‖ * ‖c - x‖ = 2 := by
    rw [norm_legEnd_sub, norm_sub_rev c x,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]
  refine ⟨⟨fun h ↦ ?_, hx, fun h ↦ ?_, Or.inl ?_⟩, volume_triangle_of_inner_eq_zero hinner hlegs⟩
  · rw [← h, sub_self, norm_zero, zero_mul] at hlegs
    exact two_ne_zero hlegs.symm
  · rw [h, inner_self_eq_zero, sub_eq_zero] at hinner
    exact hx hinner.symm
  · exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hinner

private lemma legEnd_approximatesLinearOn {c : ℝ²} {s : Set ℝ²} {ρ : ℝ} {ε : ℝ≥0} (hρ : 0 < ρ)
    (hε : 2 ≤ ε * ρ ^ 2) (hs : ∀ x ∈ s, ρ ≤ ‖x - c‖) :
    ApproximatesLinearOn (legEnd c) (ContinuousLinearMap.id ℝ ℝ²) s ε := by
  intro x hx y hy
  have hx0 := hρ.trans_le (hs x hx)
  have hy0 := hρ.trans_le (hs y hy)
  rw [ContinuousLinearMap.id_apply, legEnd, legEnd, add_sub_add_comm, add_sub_cancel_left,
    ← dist_eq_norm, LinearIsometryEquiv.dist_map,
    dist_div_norm_sq_smul (norm_pos_iff.1 hx0) (norm_pos_iff.1 hy0), Real.sq_sqrt zero_le_two,
    dist_sub_right, dist_eq_norm]
  gcongr
  rw [div_le_iff₀ (mul_pos hx0 hy0)]
  refine hε.trans ?_
  rw [sq]
  gcongr
  exacts [hs x hx, hs y hy]

/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Koizumi
(arXiv:2501.01914) gives the affirmative answer for right-angled triangles: such a set contains
the vertices of a right-angled triangle of area 1. Source: Junnosuke Koizumi, Isosceles
trapezoids of unit area with vertices in sets of infinite planar measure, arXiv:2501.01914
(trapezoid, isosceles-triangle, and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025),
4753–4758, https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area
with vertices in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral
positive and congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
public theorem rightAngledTriangle_holds : rightAngledTriangle := by
  intro A hA hvol
  obtain ⟨K, hKA, hKc, hKpos⟩ := hA.exists_lt_isCompact
    (by rw [hvol]; exact ENNReal.zero_lt_top)
  obtain ⟨U, hKU, hUo, hUvol⟩ := K.exists_isOpen_lt_add (μ := volume) hKc.measure_lt_top.ne
    (ε := ((1 / 2 : ℝ≥0) : ENNReal) * volume K) (mul_ne_zero (by norm_num) hKpos.ne')
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_thickening_subset_open hUo hKU
  obtain ⟨ε, hεK, hε : 0 < ε⟩ := ((mul_le_addHaar_image_of_lt_det volume
    (ContinuousLinearMap.id ℝ ℝ²) (m := 1 / 2)
    (by simp [ContinuousLinearMap.det])).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, hρ, hρδ, hρε⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ 2 / δ < ρ ∧ 2 / ε < ρ :=
    ((Filter.eventually_ge_atTop 1).and
      ((Filter.eventually_gt_atTop _).and (Filter.eventually_gt_atTop _))).exists
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hερ : 2 ≤ ε * ρ ^ 2 := by
    rw [div_lt_iff₀ (by exact_mod_cast hε)] at hρε
    nlinarith
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨c, hcA, hc⟩ : ∃ c ∈ A, M + ρ < ‖c‖ := by
    by_contra! h
    exact ((isBounded_iff_forall_norm_le.mpr ⟨M + ρ, h⟩).measure_lt_top (μ := volume)).ne hvol
  have hfar (x : ℝ²) (hx : x ∈ K) : ρ ≤ ‖x - c‖ := by
    linarith [hM x hx, norm_sub_norm_le c x, norm_sub_rev c x]
  have himU : legEnd c '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine hδU (mem_thickening_iff.2 ⟨x, hx, ?_⟩)
    rw [dist_eq_norm, norm_legEnd_sub, div_lt_comm₀ (hρ0.trans_le (hfar x hx)) hδ]
    exact hρδ.trans_le (hfar x hx)
  have himvol := hεK K (legEnd c) (legEnd_approximatesLinearOn hρ0 hερ hfar)
  obtain ⟨_, hyK, x, hxK, rfl⟩ := nonempty_inter_of_measure_lt_add' volume hKc.measurableSet
    hKU himU (hUvol.trans_le (by gcongr))
  exact ⟨x, hKA hxK, legEnd c x, hKA hyK, c, hcA,
    legEnd_triangle (sub_ne_zero.1 (norm_pos_iff.1 (hρ0.trans_le (hfar x hxK))))⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
