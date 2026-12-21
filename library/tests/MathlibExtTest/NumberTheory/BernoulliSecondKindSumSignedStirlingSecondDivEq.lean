/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliSecondKindSumSignedStirlingSecondDivEq
import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirlingSum

/-!
# Tests for the Stirling convolution as a sum of Bernoulli numbers of the second kind

Concrete instances of `sum_signed_stirlingSecond_div_eq`: the two-term interior case
`n = 3, k = 2`, the two-term case `n = 2, k = 1`, and the diagonal case `n = k = 3`.
-/

set_option autoImplicit false

open MathlibExt.NumberTheory.BernoulliSecondKindWanted MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BernoulliSecondKindSumSignedStirlingSecondDivEq

private theorem b0 : bernoulliSecond 0 = 1 := by
  rw [bernoulliSecond_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    signedStirlingFirst_self]
  norm_num

private theorem b1 : bernoulliSecond 1 = 1 / 2 := by
  have hs10 : signedStirlingFirst 1 0 = 0 := by decide
  have hs11 : signedStirlingFirst 1 1 = 1 := by decide
  rw [bernoulliSecond_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, hs10, hs11]
  norm_num

-- Interior two-term case: `s(3,2) S(2,2)/2 + s(3,3) S(3,2)/3 = -3/2 + 1`.
example : (∑ i ∈ Finset.Icc 2 3,
    (signedStirlingFirst 3 i : ℚ) * (Nat.stirlingSecond i 2 : ℚ) / i) = -1 / 2 := by
  have h := sum_signed_stirlingSecond_div_eq 3 2 (by decide) (by decide)
  rw [h, show (3 : ℕ) - 2 = 1 by decide, show (3 : ℕ) - 1 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_one, show Nat.factorial 2 = 2 by decide,
    show Nat.factorial 0 = 1 by decide, show Nat.factorial 1 = 1 by decide, b0, b1]
  norm_num

-- Two-term case at `k = 1`: `s(2,1) S(1,1)/1 + s(2,2) S(2,1)/2 = -1 + 1/2`.
example : (∑ i ∈ Finset.Icc 1 2,
    (signedStirlingFirst 2 i : ℚ) * (Nat.stirlingSecond i 1 : ℚ) / i) = -1 / 2 := by
  have h := sum_signed_stirlingSecond_div_eq 2 1 (by decide) (by decide)
  rw [h, show (2 : ℕ) - 1 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_one,
    show Nat.factorial 1 = 1 by decide, show Nat.factorial 0 = 1 by decide, b0, b1]
  norm_num

-- Diagonal case: the sum over `Icc 3 3` is the single term `s(3,3) S(3,3)/3`.
example : (∑ i ∈ Finset.Icc 3 3,
    (signedStirlingFirst 3 i : ℚ) * (Nat.stirlingSecond i 3 : ℚ) / i) = 1 / 3 := by
  have h := sum_signed_stirlingSecond_div_eq 3 3 (by decide) (by decide)
  rw [h, show (3 : ℕ) - 3 = 0 by decide, show (3 : ℕ) - 1 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show Nat.factorial 2 = 2 by decide,
    show Nat.factorial 3 = 6 by decide, show Nat.factorial 0 = 1 by decide, b0]
  norm_num

end MathlibExtTest.NumberTheory.BernoulliSecondKindSumSignedStirlingSecondDivEq
