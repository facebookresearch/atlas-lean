/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.CartesianNumericalRadius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open scoped InnerProductSpace

namespace CartesianNumericalRadiusTest

private abbrev Op := ℂ →L[ℂ] ℂ
private noncomputable def T : Op := (3 + 4 * Complex.I : ℂ) • (1 : Op)

-- Both coordinate-axis norms are strictly smaller than the numerical radius. The oblique
-- coefficient pair (3/5,4/5) attains it, so the maximum isn't just a maximum of the two parts.
example : ‖cartesianRealPart T‖ = 3 ∧ ‖cartesianImagPart T‖ = 4 ∧ numericalRadius T = 5 ∧
    ‖(3/5 : ℝ) • cartesianRealPart T + (4/5 : ℝ) • cartesianImagPart T‖ = 5 := by
  have hr : cartesianRealPart T = (3 : ℝ) • (1 : Op) := by
    ext
    simp [T, cartesianRealPart, realPart_apply_coe, star_smul, smul_apply, Complex.real_smul,
      Complex.ext_iff]; ring
  have hi : cartesianImagPart T = (4 : ℝ) • (1 : Op) := by
    ext
    simp [T, cartesianImagPart, imaginaryPart_apply_coe, star_smul, smul_apply, Complex.real_smul,
      Complex.ext_iff]; ring
  have dir : ‖(3/5 : ℝ) • cartesianRealPart T + (4/5 : ℝ) • cartesianImagPart T‖ = 5 := by
    rw [hr, hi, smul_smul, smul_smul, ← add_smul, norm_smul]; norm_num
  have hlo : 5 ≤ numericalRadius T := (isGreatest_norm_cartesian_combination T).2
    ⟨3/5, 4/5, by norm_num, dir⟩
  have ht : ‖T‖ = 5 := by
    rw [T, norm_smul, Complex.norm_def]; norm_num [Complex.normSq_apply]
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, le_antisymm ((numericalRadius_le_norm T).trans ht.le) hlo, dir⟩
  · rw [hr, norm_smul]; norm_num
  · rw [hi, norm_smul]; norm_num

-- The maximum-claim concerns the coefficient circle, not attainment on the Hilbert sphere.
-- In the zero space the latter is empty, but a maximizing pair still exists.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Subsingleton E] (S : E →L[ℂ] E) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ‖a • cartesianRealPart S + b • cartesianImagPart S‖ = 0 := by
  have hz : numericalRadius S = 0 := by
    apply le_antisymm _ (numericalRadius_nonneg _)
    simpa only [Subsingleton.elim S 0, norm_zero] using numericalRadius_le_norm S
  obtain ⟨a, b, hab, hv⟩ := (isGreatest_norm_cartesian_combination S).1
  exact ⟨a, b, hab, hv.trans hz⟩

end CartesianNumericalRadiusTest
