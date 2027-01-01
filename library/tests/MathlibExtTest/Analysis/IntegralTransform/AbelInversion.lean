/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathlibExt.Analysis.IntegralTransform.AbelInversion

open MeasureTheory Set Real MetaMathlibExt

namespace MathlibExtTest.Analysis.IntegralTransform.AbelInversion

-- The kernel identity on `(1, 2)`, with its integrability.
example : IntegrableOn (fun R : ℝ ↦ R / √((R ^ 2 - 1) * (4 - R ^ 2))) (Ioo 1 2) ∧
    ∫ R in Ioo (1 : ℝ) 2, R / √((R ^ 2 - 1) * (4 - R ^ 2)) = π / 2 := by
  have h : (2 : ℝ) ^ 2 = 4 := by norm_num
  constructor
  · simpa [h] using integrableOn_abelKernel (r := 1) (s := 2) zero_le_one
  · simpa [h] using integral_abelKernel (r := 1) (s := 2) zero_le_one one_lt_two

-- The case `r = 0` of the kernel identity: the integral of `1 / √(1 - R ^ 2)` over `(0, 1)`.
example : ∫ R in Ioo (0 : ℝ) 1, 1 / √(1 - R ^ 2) = π / 2 := by
  rw [← integral_abelKernel le_rfl one_pos]
  refine setIntegral_congr_fun measurableSet_Ioo fun R hR ↦ ?_
  have h : √((R ^ 2 - 0 ^ 2) * (1 ^ 2 - R ^ 2)) = R * √(1 - R ^ 2) := by
    rw [sqrt_mul (by nlinarith [hR.1]), zero_pow two_ne_zero, sub_zero, sqrt_sq hR.1.le, one_pow]
  simp only [h]
  rw [div_mul_eq_div_div, div_self hR.1.ne']

-- The inversion formula with the projection written out, for a profile that is continuously
-- differentiable on `ℝ` with compact support in `(0, ∞)`.
example {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (_ : tsupport ρ ⊆ Ioi 0) :
    let P : ℝ → ℝ := fun R ↦ ∫ z, ρ √(R ^ 2 + z ^ 2)
    DifferentiableOn ℝ P (Ioi 0) ∧ ∀ r > 0,
      IntegrableOn (fun R ↦ deriv P R / √(R ^ 2 - r ^ 2)) (Ioi r) ∧
        ρ r = -(1 / π) * ∫ R in Ioi r, deriv P R / √(R ^ 2 - r ^ 2) :=
  ⟨differentiableOn_abelTransform hρ.contDiffOn hc, fun _ hr ↦
    ⟨integrableOn_deriv_abelTransform_div hρ.contDiffOn hc hr,
      abelTransform_inversion hρ.contDiffOn hc hr⟩⟩

/-- A smooth bump function around `2`, equal to `1` on `[3 / 2, 5 / 2]` and nonzero exactly on
`(1, 3)`. -/
noncomputable def bump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

-- The bump function satisfies all the hypotheses, including a support inside `(0, ∞)`.
example : ContDiff ℝ 1 bump ∧ HasCompactSupport bump ∧ tsupport bump ⊆ Ioi 0 := by
  refine ⟨bump.contDiff, bump.hasCompactSupport, ?_⟩
  rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
  exact fun x hx ↦ by
    have : (2 : ℝ) - 1 ≤ x := hx.1
    simp only [mem_Ioi]
    linarith

-- Its value `1` at `2` is recovered from its projection.
example : ∫ R in Ioi 2, deriv (abelTransform bump) R / √(R ^ 2 - 2 ^ 2) = -π := by
  have h := abelTransform_inversion bump.contDiff.contDiffOn bump.hasCompactSupport two_pos
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)] at h
  field_simp at h
  linarith

-- At `R = 1`, the projection of `u ↦ 1 / u ^ 2` is the integral over `(1, ∞)` given by the
-- substitution, although this profile does not have compact support.
example : abelTransform (fun u ↦ 1 / u ^ 2) 1 =
    2 * ∫ u in Ioi 1, 1 / u ^ 2 * (u / √(u ^ 2 - 1 ^ 2)) :=
  abelTransform_eq_integral_Ioi _ one_pos

#print axioms integrableOn_abelKernel
#print axioms integral_abelKernel
#print axioms abelTransform_eq_integral_Ioi
#print axioms hasDerivAt_abelTransform
#print axioms integrableOn_deriv_abelTransform_div
#print axioms abelTransform_inversion

end MathlibExtTest.Analysis.IntegralTransform.AbelInversion
