/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinomialTypeSum

/-!
# Tests for the sum of the binomial maximum-likelihood terms

For $m = 8$ the sum is at most $2\sqrt{8} = 4\sqrt{2}$, and for $m = 100$ it is at most $20$.

Every hypothesis is proved.
-/

namespace MathlibExtTest.InformationTheory.BinomialTypeSumTests

open Real Finset MathlibExt.InformationTheory

/-- For $m = 8$ the sum is at most $4\sqrt{2}$. -/
example : ∑ k ∈ range 9, ((8 : ℕ).choose k : ℝ) * ((k : ℝ) / 8) ^ k *
    (1 - (k : ℝ) / 8) ^ (8 - k) ≤ 4 * √2 := by
  have h := sum_choose_mul_div_pow_le_two_mul_sqrt (m := 8) le_rfl
  have h8 : √((8 : ℕ) : ℝ) = 2 * √2 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [h8] at h
  push_cast at h
  linarith

/-- For $m = 100$ the sum is at most $20$. -/
example : ∑ k ∈ range 101, ((100 : ℕ).choose k : ℝ) * ((k : ℝ) / 100) ^ k *
    (1 - (k : ℝ) / 100) ^ (100 - k) ≤ 20 := by
  have h := sum_choose_mul_div_pow_le_two_mul_sqrt (m := 100) (by norm_num)
  have h10 : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h10] at h
  push_cast at h
  linarith

end MathlibExtTest.InformationTheory.BinomialTypeSumTests
