/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLtSqrtAddSqrt

/-!
# Tests for the uniform incomplete quadratic sum bound
-/

open Complex Finset MetaMathlibExt

-- Modulo two, x² − x vanishes identically, so both terms in the full sum are one.
example : (2 : ℝ) < Real.sqrt 2 + Real.sqrt (2 / Real.pi * 2 * Real.log 2 + 2 / 2) := by
  have h := norm_incomplete_quadratic_sum_lt_sqrt_add_sqrt 2 Nat.prime_two 1 (-1) 0
    (by decide) 2 (by decide) le_rfl
  have hsum : (∑ x ∈ Icc (1 : ℕ) 2,
      exp (2 * Real.pi * I * ((1 * x ^ 2 + (-1) * x + 0 : ℤ) : ℂ) / 2)) = 2 := by
    rw [show Icc (1 : ℕ) 2 = {1, 2} by decide]
    norm_num [Complex.exp_two_pi_mul_I]
  simpa only [Nat.cast_ofNat, hsum, Complex.norm_ofNat] using h

-- A long, noncomplete interval and a negative leading coefficient.
example :
    ‖∑ x ∈ Icc (1 : ℕ) 12,
      exp (2 * Real.pi * I * ((-3 * x ^ 2 + 5 * x + 7 : ℤ) : ℂ) / 13)‖ <
      Real.sqrt 13 + Real.sqrt (2 / Real.pi * 13 * Real.log 13 + 13 / 2) := by
  simpa only [Nat.cast_ofNat] using norm_incomplete_quadratic_sum_lt_sqrt_add_sqrt
    13 (by decide) (-3) 5 7 (by decide) 12 (by decide) (by decide)

-- The lower endpoint does not require a medium-length hypothesis.
example (p : ℕ) (hp : p.Prime) (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ‖exp (2 * Real.pi * I * ((a + b + c : ℤ) : ℂ) / p)‖ <
      Real.sqrt p + Real.sqrt (2 / Real.pi * p * Real.log p + p / 2) := by
  simpa using norm_incomplete_quadratic_sum_lt_sqrt_add_sqrt p hp a b c ha 1 le_rfl hp.one_le
