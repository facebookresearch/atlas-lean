/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlternatingFourPowBinomialSum
import Mathlib.Tactic.NormNum

/-! # Tests for the alternating binomial sum with weights `2^(2k)/(k+1)`

For `n = 3` both sides of `sum_neg_one_pow_sub_choose_four_pow_div_succ` equal `5`:
`-1 + 6 - 16 + 16 = 5` on the left and `1 + 4 = 5` on the right. For `n = 0` both sides are `1`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AlternatingFourPowBinomialSum

open Finset MetaMathlibExt

/-- For `n = 3` the left-hand side is `-1 + 6 - 16 + 16 = 5`. -/
example : ∑ k ∈ range (3 + 1),
    (-1 : ℚ) ^ (3 - k) * ((3 : ℕ).choose k : ℚ) * 2 ^ (2 * k) / (k + 1) = 5 := by
  simp [sum_range_succ, Nat.choose]
  norm_num

/-- For `n = 3` the right-hand side is `1 + 4 = 5`, so the identity reads `5 = 5`. -/
example :
    ∑ k ∈ range (3 / 2 + 1), ((3 : ℕ).choose (2 * k) : ℚ) * 2 ^ (2 * k) / (2 * k + 1) = 5 := by
  rw [← sum_neg_one_pow_sub_choose_four_pow_div_succ 3]
  simp [sum_range_succ, Nat.choose]
  norm_num

/-- For `n = 0` both sides are `1`. -/
example : ∑ k ∈ range (0 + 1), (-1 : ℚ) ^ (0 - k) * ((0 : ℕ).choose k : ℚ) * 2 ^ (2 * k) / (k + 1) =
    1 := by
  rw [sum_neg_one_pow_sub_choose_four_pow_div_succ 0]
  simp

end MathlibExtTest.Combinatorics.Enumerative.AlternatingFourPowBinomialSum
