/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.HarmonicAnalysis.OscillatoryIntegral

/-! # Tests for the bounds of integrals of `exp (i φ)`, on the phase `x ^ 2` -/

namespace MathlibExtTest.Analysis.HarmonicAnalysis.OscillatoryIntegral

open Complex Set MathlibExt.Analysis.OscillatoryIntegral
open scoped Real

private theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem hasDerivAt_two_mul (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
  simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)

/-- Away from the stationary point the integral is small, on intervals of every length. -/
example {R : ℝ} (hR : 100 ≤ R) : ‖∫ x in (100 : ℝ)..R, cexp ((x ^ 2 : ℝ) * I)‖ ≤ 1 / 50 := by
  refine (norm_integral_cexp_le_of_le_abs_deriv (d := 200) hR (by norm_num) hasDerivAt_sq
    hasDerivAt_two_mul continuous_const (fun _ _ => zero_le_two) fun x hx => ?_).trans
    (by norm_num)
  exact le_trans (by linarith [hx.1]) (le_abs_self _)

/-- On an interval through the stationary point the bound does not depend on the length. -/
example {R : ℝ} (hR : 0 ≤ R) : ‖∫ x in -R..R, cexp ((x ^ 2 : ℝ) * I)‖ ≤ 10 / √2 :=
  norm_integral_cexp_le_of_le_second_deriv (by linarith) zero_lt_two hasDerivAt_sq
    hasDerivAt_two_mul continuous_const fun _ _ => le_rfl

/-- The third derivative of `x ^ 2` vanishes, so the last error term does too. -/
example {ρ : ℝ} (hρ : 0 < ρ) : ‖∫ x in -ρ..ρ, cexp ((x ^ 2 : ℝ) * I)‖ ≤ √(2 * π) + 4 / ρ := by
  simpa using norm_integral_cexp_le_near_stationary (x₀ := 0) (s := 0) hρ hasDerivAt_sq
    hasDerivAt_two_mul (fun x => hasDerivAt_const x 2) (mul_zero 2) one_le_two
    fun _ _ => abs_zero.le

/-- The boundary terms on `[1, 2]`. -/
example : ‖(∫ x in (1 : ℝ)..2, cexp ((x ^ 2 : ℝ) * I)) -
    (cexp ((2 ^ 2 : ℝ) * I) / ((2 * 2 : ℝ) * I) - cexp ((1 ^ 2 : ℝ) * I) / ((2 * 1 : ℝ) * I))‖ ≤
      5 / 4 := by
  refine (norm_integral_cexp_sub_boundary_le (d := 2) (σ := 2) (s := 0) one_le_two zero_lt_two
    hasDerivAt_sq hasDerivAt_two_mul (fun x => hasDerivAt_const x 2) continuous_const
    (fun x hx => le_trans (by linarith [hx.1]) (le_abs_self _)) (fun _ _ => by norm_num)
    fun _ _ => abs_zero.le).trans ?_
  norm_num

end MathlibExtTest.Analysis.HarmonicAnalysis.OscillatoryIntegral
