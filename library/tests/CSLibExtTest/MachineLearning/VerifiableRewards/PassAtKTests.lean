/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.PassAtK

/-!
# Tests for the pass@k estimator

* pass@2 of `1/2` is `3/4`, the probability that one of two fair attempts succeeds.
* From `n = 5` attempts with `c = 1` success, the estimate of pass@2 is `2/5`, by the definition
  and by both product forms; with `c = 3` successes and `k = 3`, two failures cannot fill three
  draws, and the estimate is `1`; with no success it is `0`.
* The product over `k` factors when `k > n`: with `n = 2` attempts and `k = 3`, both sides are `1`.
* Unbiasedness: with `n = 4` attempts of success probability `1/2`, the mean of the estimate of
  pass@2 is `3/4`, from the theorem and from the binomial sum computed directly.
* The plug-in value with `n = 2`, `k = 2` and `p = 1/2` has mean `5/8`, strictly below `3/4`, by
  the strict inequality and by the equality cases; it is unbiased for `k = 1`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.VerifiableRewards
open scoped unitInterval

/-- The success probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

example : passAtK 2 (1 / 2) = 3 / 4 := by norm_num [passAtK]

example : Bin(2, half).real {c | 1 ≤ c} = 3 / 4 := by
  rw [← passAtK_eq_measureReal_binomial]
  norm_num [passAtK, half]

example : passAtKEstimator 5 2 1 = 2 / 5 := by
  norm_num [passAtKEstimator, Nat.choose]

example : 1 - ∏ i ∈ range 2, (((5 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - i) / ((5 : ℕ) - i) = 2 / 5 := by
  rw [← passAtKEstimator_eq_one_sub_prod (by norm_num)]
  norm_num [passAtKEstimator, Nat.choose]

example : 1 - ∏ i ∈ Ioc (5 - 1) 5, (1 - ((2 : ℕ) : ℝ) / (i : ℕ)) = 2 / 5 := by
  rw [← passAtKEstimator_eq_one_sub_prod_Ioc (by norm_num) (by norm_num)]
  norm_num [passAtKEstimator, Nat.choose]

-- The two product forms computed directly.
example : ∏ i ∈ range 2, (((5 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - i) / ((5 : ℕ) - i) = 3 / 5 := by
  norm_num [prod_range_succ]

example : ∏ i ∈ Ioc (5 - 1) 5, (1 - ((2 : ℕ) : ℝ) / (i : ℕ)) = 3 / 5 := by
  rw [show Ioc (5 - 1) 5 = {5} by rfl, prod_singleton]
  norm_num

-- With more draws than attempts, `k = 3 > n = 2`, both sides of the product form are `1`.
example : 1 - ∏ i ∈ range 3, (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - i) / ((2 : ℕ) - i) = 1 := by
  rw [← passAtKEstimator_eq_one_sub_prod (by norm_num)]
  exact passAtKEstimator_eq_one_of_lt (by norm_num)

example : ∏ i ∈ range 3, (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - i) / ((2 : ℕ) - i) = 0 := by
  norm_num [prod_range_succ]

example : passAtKEstimator 5 3 3 = 1 := passAtKEstimator_eq_one_of_lt (by norm_num)

example : passAtKEstimator 5 3 0 = 0 := passAtKEstimator_zero (by norm_num)

example : ∫ c, passAtKEstimator 4 2 c ∂Bin(4, half) = 3 / 4 := by
  rw [integral_passAtKEstimator (by norm_num)]
  norm_num [passAtK, half]

-- The same mean from the binomial sum: `(4 · 1/2 + 6 · 5/6 + 4 · 1 + 1) / 16 = 3/4`.
example : ∫ c, passAtKEstimator 4 2 c ∂Bin(4, half) = 3 / 4 := by
  rw [integral_binomial, show Iic 4 = {0, 1, 2, 3, 4} by rfl]
  norm_num [passAtKEstimator, half, Nat.choose]

example : ∫ c, plugInPassAtK 2 2 c ∂Bin(2, half) = 5 / 8 := by
  rw [integral_binomial, show Iic 2 = {0, 1, 2} by rfl]
  norm_num [plugInPassAtK, half, Nat.choose]

example : ∫ c, plugInPassAtK 2 2 c ∂Bin(2, half) < passAtK 2 half :=
  integral_plugInPassAtK_lt (by norm_num) le_rfl (by norm_num [half]) (by norm_num [half])

example : ∫ c, plugInPassAtK 2 2 c ∂Bin(2, half) < passAtK 2 half := by
  refine lt_of_le_of_ne (integral_plugInPassAtK_le 2 2 half) fun h => ?_
  rcases (integral_plugInPassAtK_eq_iff (by norm_num) half).mp h with h | h | h
  · omega
  · simp [half, Subtype.ext_iff] at h
  · simp [half, Subtype.ext_iff] at h

example (n : ℕ) (hn : 1 ≤ n) (p : I) :
    ∫ c, plugInPassAtK n 1 c ∂Bin(n, p) = passAtK 1 p :=
  (integral_plugInPassAtK_eq_iff hn p).mpr (Or.inl le_rfl)

end CSLibExtTest.MachineLearning.VerifiableRewards
