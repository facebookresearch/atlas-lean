/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The finite-height squared Perron kernel

On the vertical line of real part two, the exponential numerator with real parameter `u`
and denominator `w²` yields `2π max(u, 0)` up to an error at most `6 exp(2u) / R` at height
`R ≥ 2`. The estimate includes `u = 0` and retains the exponential decay for negative parameters.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex RectilinearRectangle Set
open scoped Interval

/-- At height `R ≥ 2` the truncated vertical integral of `exp(u w) / w²` on the line of
real part two differs from `2π max(u, 0)` by at most `6 exp(2u) / R` for every real `u`. -/
theorem squared_kernel {R : ℝ} (hR : 2 ≤ R) (u : ℝ) :
    ‖vertical R 2 (fun w => Complex.exp (u * w)) - 2 * Real.pi * (max u 0 : ℝ)‖ ≤
      6 * Real.exp (2 * u) / R := by
  have hr : 0 < R := by linarith
  let a := if 0 ≤ u then -R else R
  let f := fun w : ℂ => Complex.exp (u * w)
  have ha : |a| = R := by unfold a; split <;> simp [abs_of_pos hr]
  have hb (x) (hx : x ∈ [[a, (2 : ℝ)]]) (y : ℝ) : ‖f (x + y * I)‖ ≤ Real.exp (2 * u) := by
    simp only [f, norm_exp, Real.exp_le_exp, mul_re, ofReal_re, add_re, I_re, ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    rw [mul_comm u x]
    by_cases hu : 0 ≤ u
    · rw [show a = -R from ite_eq_left hu, uIcc_of_le (by linarith)] at hx
      exact mul_le_mul_of_nonneg_right hx.2 hu
    · rw [show a = R from ite_eq_right hu, uIcc_of_ge hR] at hx
      exact mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hu)
  have hv : ‖vertical R a f‖ ≤ Real.exp (2 * u) / R ^ 2 * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
    have hn : R ≤ ‖(a : ℂ) + y * I‖ := by
      simpa [ha] using abs_re_le_norm ((a : ℂ) + y * I)
    rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
    exact div_le_div₀ (Real.exp_pos _).le (hb a left_mem_uIcc y)
      (by positivity) (pow_le_pow_left₀ hr.le hn 2)
  have hrect : (ofBounds a 2 (-R) R).boundaryIntegral (fun w => f w * (w ^ 2)⁻¹) =
      I * (2 * Real.pi * (max u 0 : ℝ)) := by
    by_cases hu : 0 ≤ u
    · rw [show a = -R from ite_eq_left hu, max_eq_left hu]
      have hd : deriv f 0 = u := by
        simpa [f] using! (((hasDerivAt_id' (0 : ℂ)).const_mul (u : ℂ)).cexp).deriv
      have he := boundaryIntegral_ofBounds_mul_inv_sub_sq (x₀ := -R) (x₁ := 2) (y₀ := -R)
        (y₁ := R) (c := 0) (ψ := f) (by simpa) (by norm_num) (by simpa) (by simpa)
        isOpen_univ (subset_univ _) (by unfold f; fun_prop)
      simpa [hd, mul_comm, mul_left_comm, mul_assoc] using he
    · rw [show a = R from ite_eq_right hu, max_eq_right (le_of_not_ge hu)]
      simp only [ofReal_zero, mul_zero]
      apply boundaryIntegral_eq_zero
      refine (show Differentiable ℂ f by unfold f; fun_prop).differentiableOn.mul
        (DifferentiableOn.inv (by fun_prop) ?_)
      intro w hw
      rw [carrier, Complex.Rectangle, mem_reProdIm] at hw
      have hw' := hw.1
      rw [ofBounds_first_re, ofBounds_second_re, uIcc_of_ge hR] at hw'
      exact pow_ne_zero _ (fun h => by have h2 := hw'.1; norm_num [h] at h2)
  have h := vertical_sub_bound (f := f) hr hrect (fun x hx y _ => hb x hx y)
  refine h.trans ((add_le_add le_rfl hv).trans ?_)
  have hw : |2 - a| ≤ 2 * R := by
    linarith [abs_sub 2 a, show |(2 : ℝ)| = 2 by norm_num]
  rw [abs_of_pos (show 0 < R - -R by linarith)]
  calc
    _ ≤ 2 * Real.exp (2 * u) * (2 * R) / R ^ 2 +
        Real.exp (2 * u) / R ^ 2 * (R - -R) := by gcongr
    _ = _ := by field_simp; ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
