/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.BinomialFactorialMoments

/-!
# Tests for the factorial moments of the binomial law

* The algebraic identity with `n = 4`, `k = 2`, `x = 2` and `y = 3`, where both sides are `600`,
  and with `k > n`, where both sides are `0`.
* The factorial moments of `Bin(4, 1/2)`: `E C(X, 2) = 3/2`, `E C(4 - X, 1) = 2`, and `0` for
  `k = 5 > 4`.
-/

namespace MathlibExtTest.Probability.Distributions.BinomialFactorialMoments

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

example : ∑ c ∈ range 5, ((4 : ℕ).choose c : ℤ) * c.choose 2 * 2 ^ c * 3 ^ (4 - c) = 600 := by
  rw [sum_choose_mul_choose_mul_pow_mul_pow]
  decide

example : ∑ c ∈ range 5, ((4 : ℕ).choose c : ℤ) * (4 - c).choose 2 * 2 ^ c * 3 ^ (4 - c) =
    6 * 9 * 25 := by
  rw [sum_choose_mul_choose_sub_mul_pow_mul_pow]
  decide

example (x y : ℚ) :
    ∑ c ∈ range 4, ((3 : ℕ).choose c : ℚ) * c.choose 5 * x ^ c * y ^ (3 - c) = 0 := by
  rw [sum_choose_mul_choose_mul_pow_mul_pow, Nat.choose_eq_zero_of_lt (by norm_num : 3 < 5)]
  simp

/-- The success probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

example : ∫ c, (c.choose 2 : ℝ) ∂Bin(4, half) = 3 / 2 := by
  rw [integral_choose_binomial]
  norm_num [half, Nat.choose]

example : ∫ c, ((4 - c).choose 1 : ℝ) ∂Bin(4, half) = 2 := by
  rw [integral_choose_sub_binomial]
  norm_num [half]

example (p : I) : ∫ c, (c.choose 5 : ℝ) ∂Bin(4, p) = 0 := by
  rw [integral_choose_binomial]
  simp

end MathlibExtTest.Probability.Distributions.BinomialFactorialMoments
