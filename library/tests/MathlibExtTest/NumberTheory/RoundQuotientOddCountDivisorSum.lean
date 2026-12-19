/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RoundQuotientOddCount

/-! # Tests for the divisor-sum formula for odd rounded quotients -/

open Finset MetaMathlibExt

-- The rounded quotients at five are 5, 3, 2, 1, 1. Among the integers 1 to 10,
-- divisors of residue 1 contribute 10 + 2 + 1; those of residue 3 contribute 3 + 1.
example : (roundQuotientOddCount 5 : ℤ) = 4 ∧
    (-5 + ∑ k ∈ Icc 1 10,
      (((k.divisors.filter (· % 4 = 1)).card : ℤ) -
        (k.divisors.filter (· % 4 = 3)).card)) = (4 : ℤ) := by
  refine ⟨?_, by decide +kernel⟩
  rw [roundQuotientOddCount_eq_alternating_sum]
  decide +kernel

-- Both sums are empty at zero.
example : (roundQuotientOddCount 0 : ℤ) = 0 ∧
    (-(0 : ℤ) + ∑ k ∈ Icc (1 : ℕ) 0,
      (((k.divisors.filter (· % 4 = 1)).card : ℤ) -
        (k.divisors.filter (· % 4 = 3)).card)) = 0 := by
  refine ⟨?_, by decide +kernel⟩
  rw [roundQuotientOddCount_eq_alternating_sum]
  decide +kernel

example : (roundQuotientOddCount 5 : ℤ) =
    -5 + ∑ k ∈ Icc 1 (2 * 5),
      (((k.divisors.filter (· % 4 = 1)).card : ℤ) - (k.divisors.filter (· % 4 = 3)).card) :=
  roundQuotientOddCount_eq_sum_divisor_difference 5
