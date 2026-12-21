/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt

/-!
# Corollaries of the short monic cubic sum bounds

The first bound gives a normalized fourth-power estimate for coefficients `b = -2`, `c = 3`.
The second gives a squared-norm estimate for `b = 5`, `c = -7`. Both use a prime modulus and
the length range `4 p^(1/3) < B < sqrt (p/12)`.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.4.
-/

namespace MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt

open Complex Finset

example (p : ℕ) (hp : p.Prime) (B : ℕ)
    (hB₁ : 4 * (p : ℝ) ^ ((1 : ℝ) / 3) < B)
    (hB₂ : (B : ℝ) < Real.sqrt (p / 12)) :
    ‖∑ x ∈ Icc 1 B,
      exp (2 * Real.pi * I * ((x ^ 3 + (-2 : ℤ) * x ^ 2 + 3 * x : ℤ) : ℂ) / p)‖ ^ 4 /
        ((B : ℝ) * p) < Real.log ((B : ℝ) ^ 3 / p) * Real.log ((B : ℝ) * p) := by
  have h := (MetaMathlibExt.norm_incomplete_monic_cubic_sum_lt p hp (-2) 3 B hB₁ hB₂).1
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hB : (0 : ℝ) < B := lt_trans (by positivity) hB₁
  have ht : 0 ≤ Real.log ((B : ℝ) ^ 3 / p) := by
    have hr : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = p := by
      simpa using Real.rpow_inv_natCast_pow hP.le (by decide : (3 : ℕ) ≠ 0)
    have hc : (4 * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (B : ℝ) ^ 3 := by gcongr
    rw [mul_pow, hr] at hc
    have hx : 1 ≤ (B : ℝ) ^ 3 / p := by
      rw [le_div_iff₀ hP]
      norm_num only [Nat.cast_ofNat] at hc
      nlinarith only [hc, hP]
    exact Real.log_nonneg hx
  have hu : 0 ≤ Real.log ((B : ℝ) * p) := by
    have hP1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hroot1 := Real.one_le_rpow hP1 (by norm_num : 0 ≤ (1 : ℝ) / 3)
    exact Real.log_nonneg (by nlinarith only [hB₁, hP1, hroot1])
  have hpow := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)
  rw [mul_pow, mul_pow, show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (mul_nonneg hB.le hP.le) (by decide),
    Real.rpow_inv_natCast_pow ht (by decide), Real.rpow_inv_natCast_pow hu (by decide)] at hpow
  rw [div_lt_iff₀ (mul_pos hB hP)]
  nlinarith only [hpow]

example (p : ℕ) (hp : p.Prime) (B : ℕ)
    (hB₁ : 4 * (p : ℝ) ^ ((1 : ℝ) / 3) < B)
    (hB₂ : (B : ℝ) < Real.sqrt (p / 12)) :
    ‖∑ x ∈ Icc 1 B,
      exp (2 * Real.pi * I * ((x ^ 3 + (5 : ℤ) * x ^ 2 + (-7) * x : ℤ) : ℂ) / p)‖ ^ 2 <
        Real.sqrt ((B : ℝ) * p) * Real.log p := by
  have h := (MetaMathlibExt.norm_incomplete_monic_cubic_sum_lt p hp 5 (-7) B hB₁ hB₂).2
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hB : (0 : ℝ) < B := lt_trans (by positivity) hB₁
  have hpLog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hpow := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, show ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hpLog (by decide)] at hpow
  have hroot : (((B : ℝ) * p) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((B : ℝ) * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hB.le hP.le), Real.sqrt_eq_rpow]
    norm_num
  simpa only [hroot] using hpow

end MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt
