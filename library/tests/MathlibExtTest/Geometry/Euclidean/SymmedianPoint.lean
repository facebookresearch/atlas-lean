/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.SymmedianPoint
import Mathlib.Tactic.NormNum

/-! Plain-import checks for the position and distance ratios of the symmedian point. -/

open Complex
open scoped ComplexConjugate

/-- In the right triangle with vertices `0, 1, I`, the symmedian point has real and imaginary
parts both `1/4`, its distances to the hypotenuse and the line from `I` to `0` satisfy the
side ratio, and it belongs to the reflected median through `1`. -/
example : ∃ K : ℂ, K = ⟨1 / 4, 1 / 4⟩ ∧
    (Metric.infDist K (affineSpan ℝ ({1, I} : Set ℂ) : Set ℂ) / ‖I - 1‖ =
      Metric.infDist K (affineSpan ℝ ({I, 0} : Set ℂ) : Set ℂ) / ‖(0 : ℂ) - I‖) ∧
    (∃ t : ℝ, K - 1 = t • (Submodule.reflection
      (ℝ ∙ (NormedSpace.normalize (I - 1) + NormedSpace.normalize ((0 : ℂ) - 1))))
      ((I - 1) + ((0 : ℂ) - 1))) := by
  have htri : AffineIndependent ℝ ![(0 : ℂ), 1, I] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    obtain ⟨z, hz⟩ := (collinear_iff_of_mem (by simp : (0 : ℂ) ∈ ({0, 1, I} : Set ℂ))).mp h
    obtain ⟨r, hr⟩ := hz 1 (by simp)
    obtain ⟨s, hs⟩ := hz I (by simp)
    have h₁ : r * z.re = 1 := by simpa using (congrArg Complex.re hr).symm
    have h₂ : r * z.im = 0 := by simpa using (congrArg Complex.im hr).symm
    have h₃ : s * z.im = 1 := by simpa using (congrArg Complex.im hs).symm
    have hr0 : r ≠ 0 := by intro h'; simp [h'] at h₁
    simp [(mul_eq_zero.mp h₂).resolve_left hr0] at h₃
  have hdim : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis
  obtain ⟨K, hK, _, hRatio, _, _, hSymmB, _⟩ :=
    EuclideanGeometry.symmedian_point hdim (0 : ℂ) 1 I htri
  refine ⟨K, ?_, ?_, ?_⟩
  · have hI : ‖I - 1‖ ^ 2 = (2 : ℝ) := by
      rw [Complex.sq_norm]
      norm_num [normSq_apply, sub_re, sub_im]
    simp only [dist_eq_norm, vsub_eq_sub, vadd_eq_add] at hK
    rw [hK]
    apply Complex.ext <;>
      norm_num [hI, add_re, add_im, sub_re, sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · simpa only [dist_eq_norm] using hRatio.1
  · simpa only [vsub_eq_sub] using hSymmB

/-- The theorem also applies directly to the real coordinate plane, with no complex coordinates
in the hypotheses or the resulting distance-ratio equations. -/
example (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C]) :
    ∃ K : EuclideanSpace ℝ (Fin 2),
      Metric.infDist K (affineSpan ℝ {B, C} : Set _) / dist C B =
        Metric.infDist K (affineSpan ℝ {C, A} : Set _) / dist A C ∧
      Metric.infDist K (affineSpan ℝ {C, A} : Set _) / dist A C =
        Metric.infDist K (affineSpan ℝ {A, B} : Set _) / dist B A := by
  obtain ⟨K, _, _, hRat, _⟩ := EuclideanGeometry.symmedian_point finrank_euclideanSpace_fin A B C h
  exact ⟨K, hRat⟩
