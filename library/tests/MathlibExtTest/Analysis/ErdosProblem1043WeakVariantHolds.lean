/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1043WeakVariantHolds

/-!
# Tests for the projection bound 3.3 of a polynomial sublevel set

The bound is applied to the lemniscate polynomial `X ^ 2 - 1` and to `X ^ 8 - 1`, combined with the
failure of the bound `2`, and turned into a bound for the segments inside a sublevel set. Two
examples show that neither the degree hypothesis nor the monic hypothesis can be dropped.
-/

open Polynomial
open scoped ENNReal
open MathlibExt.Analysis.ErdosProblem1043Wanted

namespace MathlibExtTest.Analysis.ErdosProblem1043WeakVariantHolds

/-- The lemniscate `{z : |z ^ 2 - 1| ≤ 1}` has a projection of length at most `3.3`. -/
example : ∃ u : ℂ, ‖u‖ = 1 ∧ projectionLength (X ^ 2 - 1) u ≤ 3.3 :=
  weakVariant_holds _ (monic_X_pow_sub_one two_ne_zero) (by
    rw [← C_1, degree_X_pow_sub_C two_pos]; norm_num)

/-- The bound applies to `X ^ 8 - 1`, a polynomial of higher degree. -/
example : ∃ u : ℂ, ‖u‖ = 1 ∧ projectionLength (X ^ 8 - 1) u ≤ 3.3 :=
  weakVariant_holds _ (monic_X_pow_sub_one (by norm_num)) (by
    rw [← C_1, degree_X_pow_sub_C (by norm_num)]; norm_num)

/-- For some polynomial there is a unit direction with projection length in `(2, 3.3]`. -/
example : ∃ f : ℂ[X], f.Monic ∧ f.degree ≥ 1 ∧
    ∃ u : ℂ, ‖u‖ = 1 ∧ 2 < projectionLength f u ∧ projectionLength f u ≤ 3.3 := by
  have h := conjecture_refuted
  unfold conjecture at h
  push Not at h
  obtain ⟨f, hf, hdeg, hlong⟩ := h
  obtain ⟨u, hu, hle⟩ := weakVariant_holds f hf hdeg
  exact ⟨f, hf, hdeg, u, hu, hlong u hu, hle⟩

/-- A segment inside a sublevel set projects to a segment that is no longer than the projection
of the sublevel set. -/
private lemma edist_projection_le {f : ℂ[X]} {u z w : ℂ} (h : segment ℝ z w ⊆ levelSet f) :
    edist ((ℝ ∙ u).orthogonalProjectionOnto z) ((ℝ ∙ u).orthogonalProjectionOnto w) ≤
      projectionLength f u := by
  rw [← MeasureTheory.hausdorffMeasure_segment]
  refine MeasureTheory.measure_mono ?_
  calc
    segment ℝ ((ℝ ∙ u).orthogonalProjectionOnto z) ((ℝ ∙ u).orthogonalProjectionOnto w) =
        (ℝ ∙ u).orthogonalProjectionOnto '' segment ℝ z w :=
      (image_segment ℝ (ℝ ∙ u).orthogonalProjectionOnto.toLinearMap.toAffineMap z w).symm
    _ ⊆ _ := Set.image_mono h

/-- There is a direction in which every segment inside the sublevel set projects to a segment of
length at most `3.3`. -/
example {f : ℂ[X]} (hf : f.Monic) (hdeg : f.degree ≥ 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z w : ℂ, segment ℝ z w ⊆ levelSet f →
      edist ((ℝ ∙ u).orthogonalProjectionOnto z) ((ℝ ∙ u).orthogonalProjectionOnto w) ≤ 3.3 := by
  obtain ⟨u, hu, hle⟩ := weakVariant_holds f hf hdeg
  exact ⟨u, hu, fun _ _ h ↦ (edist_projection_le h).trans hle⟩

/-- If a sublevel set contains the disc of radius `4`, then all its projections are longer than
`3.3`. -/
private lemma not_projectionLength_le {f : ℂ[X]} (hf : ∀ z : ℂ, ‖z‖ ≤ 4 → z ∈ levelSet f) {u : ℂ}
    (hu : ‖u‖ = 1) : ¬ projectionLength f u ≤ 3.3 := by
  have hseg : segment ℝ (0 : ℂ) ((4 : ℝ) • u) ⊆ levelSet f := by
    have hball := (convex_closedBall (0 : ℂ) 4).segment_subset
      (Metric.mem_closedBall_self (by norm_num)) (y := (4 : ℝ) • u) (by simp [hu])
    exact fun z hz ↦ hf z (by simpa using hball hz)
  intro h
  have h₁ := (edist_projection_le (u := u) hseg).trans h
  have hmem : (4 : ℝ) • u ∈ (ℝ ∙ u) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have h₂ : ‖(ℝ ∙ u).orthogonalProjectionOnto ((4 : ℝ) • u)‖ = 4 := by
    change ‖(ℝ ∙ u).starProjection ((4 : ℝ) • u)‖ = 4
    rw [Submodule.starProjection_eq_self_iff.2 hmem, norm_smul, hu]
    norm_num
  rw [map_zero, edist_dist, dist_zero_left, h₂,
    ENNReal.ofScientific_eq_coe_ofScientific, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
    ENNReal.coe_toReal, NNReal.coe_ofScientific] at h₁
  norm_num at h₁

/-- The degree hypothesis is needed: the sublevel set of the monic polynomial `1` is the plane. -/
example : ¬ ∃ u : ℂ, ‖u‖ = 1 ∧ projectionLength 1 u ≤ 3.3 := by
  rintro ⟨u, hu, h⟩
  exact not_projectionLength_le (fun z _ ↦ by simp [levelSet]) hu h

/-- The monic hypothesis is needed: the sublevel set of `X / 4` is the disc of radius `4`. -/
example : ¬ ∃ u : ℂ, ‖u‖ = 1 ∧ projectionLength (C (1 / 4) * X) u ≤ 3.3 := by
  rintro ⟨u, hu, h⟩
  refine not_projectionLength_le (fun z hz ↦ ?_) hu h
  simp only [levelSet, Set.mem_ofPred_eq, eval_mul, eval_C, eval_X, norm_mul]
  norm_num
  linarith

end MathlibExtTest.Analysis.ErdosProblem1043WeakVariantHolds
