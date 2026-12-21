/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Choose.AlternatingShiftedSum

namespace MetaMathlibExt

open Finset

-- At ℓ = n, j = 1 and s = 0, the result is the corner entry of Pascal's triangle.
example {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (n.choose i : ℤ) * (-1) ^ i * ((n - i).choose n : ℤ) = 1 := by
  simpa using alternating_sum_choose_mul_choose_sub (ℓ := n) (n := n) (j := 1) (s := 0)
    hn le_rfl le_rfl (by simp)

-- All four summands contribute, with a nonzero shift and j greater than one.
example :
    ∑ i ∈ range 4, ((3 : ℕ).choose i : ℤ) * (-1) ^ i * ((11 - i).choose 7 : ℤ) = 70 :=
  alternating_sum_choose_mul_choose_sub (ℓ := 3) (n := 11) (j := 2) (s := 1)
    (hℓ := by decide) (hℓn := by decide) (hj := by decide) (hjn := by decide)

-- The general theorem permits a zero difference order, with a nonzero shift.
example :
    ∑ i ∈ range 1, ((0 : ℕ).choose i : ℤ) * (-1) ^ i * ((3 - i).choose 1 : ℤ) = 3 := by
  calc
    _ = ((3 : ℕ).choose 1 : ℤ) :=
      alternating_sum_choose_mul_choose_sub_of_le_of_pos
        (ℓ := 0) (n := 3) (j := 1) (s := 1) (by decide) le_rfl
    _ = 3 := by decide

-- The general theorem also permits a lower binomial index greater than n.
example :
    ∑ i ∈ range 2, ((1 : ℕ).choose i : ℤ) * (-1) ^ i * ((1 - i).choose 2 : ℤ) = 0 := by
  simpa using alternating_sum_choose_mul_choose_sub_of_le_of_pos
    (ℓ := 1) (n := 1) (j := 2) (s := 0) le_rfl (by decide)

end MetaMathlibExt
