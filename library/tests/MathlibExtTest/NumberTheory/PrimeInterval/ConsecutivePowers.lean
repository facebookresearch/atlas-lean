/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.Assembly
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula

namespace MathlibExtTest.NumberTheory.PrimeInterval.ConsecutivePowers

open MetaMathlibExt

-- For `n = 1` the prime `2` lies strictly between `1 ^ 155` and `2 ^ 155`.
example : Nat.Prime 2 ∧ 1 ^ 155 < 2 ∧ 2 < 2 ^ 155 := by
  norm_num

-- The public theorem at `n = 2`.
example : ∃ p : ℕ, p.Prime ∧ 2 ^ 155 < p ∧ p < (2 + 1) ^ 155 :=
  exists_prime_between_pow_155 2 (by norm_num)

-- The kernel at `s = 1` is `x (e ^ δ - 1) ^ (k + 1)`.
example : smoothKernel 2 1 1 1 = ((2 * (Real.exp 1 - 1) ^ (1 + 1) : ℝ) : ℂ) :=
  smoothKernel_one (by norm_num) 1

-- The spline weights are nonnegative.
example (v : ℝ) : 0 ≤ splineWeight 1 3 v :=
  splineWeight_nonneg (by norm_num) 3 v

-- The weight `splineWeight δ k` vanishes outside `[0, (k + 1) δ]`.
example : splineWeight 1 1 5 = 0 :=
  splineWeight_eq_zero (by norm_num) 1 (by norm_num)

-- Where the triangle weight is positive, its argument lies in `(0, 2 δ)`.
example {v : ℝ} (h : 0 < splineWeight 1 1 v) : 0 < v ∧ v < 2 := by
  simpa using lt_of_splineWeight_one_pos (by norm_num) h

end MathlibExtTest.NumberTheory.PrimeInterval.ConsecutivePowers
