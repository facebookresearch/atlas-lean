/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeroOneNivenMultiples

example : ∃ N : ℕ, 0 < N ∧ 12 ∣ N ∧ (Nat.digits 10 N).sum = 12 ∧
    ∀ d ∈ Nat.digits 10 N, d = 0 ∨ d = 1 :=
  Nat.exists_zero_one_multiple_digit_sum (by decide) (by decide)

#print axioms Nat.exists_zero_one_multiple_digit_sum
