/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Parameterizing the unit circle and evaluating the extremal integral

The factorization of `1 + exp (θ * I)` at the half angle reduces its norm to
twice the absolute value of a cosine. The resulting integral is `A₁ = 8`.

## References

[E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, (4), and proof of Theorem 2)][saffSheilSmall1974].
-/

open scoped Real

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

/-- Every unit complex number has a representative angle in the closed interval
from zero to two pi. -/
public lemma exists_angle (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * θ) = z := by
  have ha : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  by_cases hn : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hn, ?_⟩, ?_⟩
    · linarith [Complex.arg_le_pi z, Real.pi_pos]
    · rwa [mul_comm]
  · refine ⟨z.arg + 2 * π, ⟨?_, ?_⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · linarith
    · rw [mul_comm, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact (Complex.exp_mul_I_periodic (z.arg : ℂ)).trans ha

private lemma norm_one_add_exp (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.cos (θ / 2)| := by
  let u := θ / 2
  have hu : (u : ℂ) + (u : ℂ) = θ := by
    rw [← Complex.ofReal_add, show u + u = θ from add_halves θ]
  have hf : 2 * Complex.cos u * Complex.exp (u * Complex.I) =
      1 + Complex.exp (θ * Complex.I) := by
    rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add, ← add_mul,
      ← add_mul, hu, neg_add_cancel, zero_mul, Complex.exp_zero, add_comm]
  rw [← hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_two,
    ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]

private lemma integral_abs_cos :
    (∫ x in (0 : ℝ)..π, |Real.cos x|) = 2 := by
  have h₁ : (∫ x in (0 : ℝ)..π / 2, |Real.cos x|) = ∫ x in (0 : ℝ)..π / 2, Real.cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)] at hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have h₂ : (∫ x in π / 2..π, |Real.cos x|) = ∫ x in π / 2..π, -Real.cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : π / 2 ≤ π)] at hx
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1
      (by linarith [hx.2, Real.pi_pos]))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_cos.abs.intervalIntegrable 0 (π / 2))
    (Real.continuous_cos.abs.intervalIntegrable (π / 2) π),
    h₁, h₂, intervalIntegral.integral_neg, integral_cos, integral_cos,
    Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi]
  norm_num

/-- The integral of the distance to the point `-1` over one turn of the unit circle
is eight. Derived here from the half-angle formula and the integral of cosine.

Source: [E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (proof of Theorem 2, case `q = 1`)][saffSheilSmall1974]. -/
public lemma integral_norm_one_add_exp :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖) = 8 := by
  simp_rw [norm_one_add_exp]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x : ℝ => |Real.cos x|) (by norm_num : (2 : ℝ) ≠ 0),
    zero_div, show 2 * π / 2 = π by ring, integral_abs_cos, smul_eq_mul]
  norm_num

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
