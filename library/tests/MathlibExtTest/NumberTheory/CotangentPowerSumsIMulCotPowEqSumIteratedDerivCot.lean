/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! # Tests for `MathlibExt.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot` -/

namespace MathlibExtTest.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot

open MetaMathlibExt

-- At `r = 1` the sum has a single term with `c_{1,1} = 1`.
example (x : ℝ) (hx : Real.sin x ≠ 0) :
    (Complex.I * (Real.cot x : ℂ)) ^ 1 = Complex.I * (Real.cot x : ℂ) := by
  have h := I_mul_cot_pow_eq_sum_iteratedDeriv_cot 1 x hx
  rw [Finset.Icc_self, Finset.sum_singleton, show (1 : ℕ) - 1 = 0 by decide,
    iteratedDeriv_zero, cotangentPowerCoeff_one_one] at h
  linear_combination h

-- At `r = 2` the identity reads `(i cot x)^2 = 1 + cot' x`: the even constant term is `1` and
-- the coefficient row is `(c_{2,1}, c_{2,2}) = (0, -1)`.
example (x : ℝ) (hx : Real.sin x ≠ 0) :
    (Complex.I * (Real.cot x : ℂ)) ^ 2 = 1 + ((deriv Real.cot x : ℝ) : ℂ) := by
  have hc21 : cotangentPowerCoeff 2 1 = 0 :=
    cotangentPowerCoeff_eq_zero_of_mod_two_ne (by decide) (by decide) (by decide)
  have hc22 : cotangentPowerCoeff 2 2 = -1 := cotangentPowerCoeff_two_two
  have h := I_mul_cot_pow_eq_sum_iteratedDeriv_cot 2 x hx
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    show (1 : ℕ) - 1 = 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
    iteratedDeriv_zero, iteratedDeriv_one, hc21, hc22] at h
  push_cast at h ⊢
  linear_combination h - ((deriv Real.cot x : ℝ) : ℂ) * Complex.I_sq

-- At `r = 3` the identity reads `(i cot x)^3 = i cot x - (i / 2) cot'' x`: the odd constant term
-- is `0` and the coefficient row is `(c_{3,1}, c_{3,2}, c_{3,3}) = (1, 0, 1/2)`.
example (x : ℝ) (hx : Real.sin x ≠ 0) :
    (Complex.I * (Real.cot x : ℂ)) ^ 3 =
      Complex.I * (Real.cot x : ℂ) - Complex.I / 2 * ((deriv (deriv Real.cot) x : ℝ) : ℂ) := by
  have hc31 : cotangentPowerCoeff 3 1 = 1 := by
    rw [cotangentPowerCoeff, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.sum_insert, Nat.stirlingFirst, Nat.choose]
    norm_num
  have hc32 : cotangentPowerCoeff 3 2 = 0 :=
    cotangentPowerCoeff_eq_zero_of_mod_two_ne (by decide) (by decide) (by decide)
  have hc33 : cotangentPowerCoeff 3 3 = 1 / 2 := by
    simp [cotangentPowerCoeff, Nat.stirlingFirst]
  have hd2 : iteratedDeriv 2 Real.cot x = deriv (deriv Real.cot) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h := I_mul_cot_pow_eq_sum_iteratedDeriv_cot 3 x hx
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    show (1 : ℕ) - 1 = 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
    show (3 : ℕ) - 1 = 2 by decide, iteratedDeriv_zero, hd2, hc31, hc32, hc33] at h
  push_cast at h ⊢
  linear_combination h + Complex.I * ((deriv (deriv Real.cot) x : ℝ) : ℂ) / 2 * Complex.I_sq

end MathlibExtTest.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot

-- Extended boundary `r = 0`: directly applies the theorem without `1 ≤ r` (empty sum).
example (x : ℝ) (hx : Real.sin x ≠ 0) :
    (Complex.I * Real.cot x) ^ 0 = ((-1) ^ 0 + 1) / 2 +
      ∑ j ∈ Finset.Icc 1 0, (MetaMathlibExt.cotangentPowerCoeff 0 j : ℂ) * Complex.I ^ j *
        ((iteratedDeriv (j - 1) Real.cot x : ℝ) : ℂ) :=
  MetaMathlibExt.I_mul_cot_pow_eq_sum_iteratedDeriv_cot 0 x hx
