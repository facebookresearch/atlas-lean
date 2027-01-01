/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorCountRpow

open MetaMathlibExt

-- The bound also applies at zero, where its right-hand side vanishes.
example : ((0 : ℕ).divisors.card : ℝ) ≤ 0 := by
  have hε : (0 : ℝ) < 1 / 3 := by norm_num
  obtain ⟨C, _, h⟩ := exists_card_divisors_le_mul_rpow hε
  simpa only [Nat.cast_zero, Real.zero_rpow hε.ne', mul_zero] using h 0

-- One constant works for all n after raising the count to any fixed positive power.
example {k : ℕ} (hk : k ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ^ k ≤ A * n := by
  obtain ⟨C, hC, h⟩ := exists_card_divisors_le_mul_rpow (ε := (k : ℝ)⁻¹) (by positivity)
  refine ⟨C ^ k, pow_pos hC k, fun n ↦ ?_⟩
  simpa only [mul_pow, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hk] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) (h n) k
