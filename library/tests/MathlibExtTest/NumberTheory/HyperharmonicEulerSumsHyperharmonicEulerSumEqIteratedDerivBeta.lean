/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumEqIteratedDerivBeta
import Mathlib.Tactic.NormNum

/-!
# Tests for the Beta-function evaluation of hyperharmonic Euler sums

At `k = p = 0`, `r = 1 / 2` and `a = 1` the theorem evaluates the infinite series
`∑ (1/2)_n / (n! (n + 1))` as `Γ(1) Γ(1/2) / Γ(3/2) = 2`. A second instance, with
`Re r = 3 / 2 ≥ 1` and `Re a = -1 / 2 ≤ 0`, lies outside the region where the Beta series
itself converges, and uses one derivative in each variable.

## References

* Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
  INTEGERS 26 (2026), Article A81, Theorem 1.
-/

namespace MathlibExtTest.NumberTheory
namespace HyperharmonicEulerSumsHyperharmonicEulerSumEqIteratedDerivBeta

open MetaMathlibExt

private lemma two_mul_ne_one (m : ℕ) : (2 : ℝ) * m ≠ 1 := by
  intro h
  have h' : 2 * m = 1 := by exact_mod_cast h
  omega

/-- The sum `∑ (1/2)_n / (n! (n + 1))` equals `B(1, 1/2) = 2`. -/
example : hyperharmonicEulerSum 0 (1 / 2) 1 1 = 2 := by
  have h := hyperharmonicEulerSum_eq_iteratedDeriv_beta 0 0 (1 / 2) 1 (by norm_num) (by norm_num)
    (fun m hm => two_mul_ne_one m (by
      have := congrArg Complex.re hm
      norm_num at this
      linarith))
    (fun m hm => by
      have := congrArg Complex.re hm
      norm_num at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hG : Complex.Gamma (1 + 1 - 1 / 2) = 1 / 2 * Complex.Gamma (1 / 2) := by
    rw [show (1 : ℂ) + 1 - 1 / 2 = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]
  have hne : Complex.Gamma (1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, iteratedDeriv_zero,
    Nat.cast_zero, zero_add] at h
  rw [h, hG, Complex.Gamma_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp

/-- An instance beyond the convergence region of the Beta series: `Re r = 3 / 2 ≥ 1`,
`Re a = -1 / 2 ≤ 0`, one derivative in `r` and one in `a`. -/
example : hyperharmonicEulerSum 1 (3 / 2) 2 (-1 / 2) =
    -deriv (fun b => deriv (fun s =>
      Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) (3 / 2))
        (-1 / 2) := by
  have h := hyperharmonicEulerSum_eq_iteratedDeriv_beta 1 1 (3 / 2) (-1 / 2) (by norm_num)
    (by norm_num)
    (fun m hm => two_mul_ne_one m (by
      have := congrArg Complex.re hm
      norm_num at this
      linarith))
    (fun m hm => two_mul_ne_one m (by
      have := congrArg Complex.re hm
      norm_num at this
      linarith))
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, iteratedDeriv_one] at h
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [h]
  ring

end HyperharmonicEulerSumsHyperharmonicEulerSumEqIteratedDerivBeta
end MathlibExtTest.NumberTheory
