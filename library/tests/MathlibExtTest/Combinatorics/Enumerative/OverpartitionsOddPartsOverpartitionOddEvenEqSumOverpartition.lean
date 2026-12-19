/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEvenEqSumOverpartition

/-!
# Tests for overpartitions of even numbers into odd parts

The square shifts are tested with positive residual arguments, multiple contributions,
and an inclusive endpoint.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEvenEqSumOverpartition

open MetaMathlibExt

example : overpartitionOddPartsCount 6 =
    Nat.card (Nat.Overpartition 3) + 2 * Nat.card (Nat.Overpartition 1) := by
  have hs : (Finset.Icc 1 3).filter (fun k => 2 * k ^ 2 ≤ 3) = {1} := by decide
  simpa only [hs, Finset.sum_singleton, Nat.reduceMul, Nat.reducePow, Nat.reduceSub]
    using overpartitionOdd_even_eq_sum_overpartition 3

example : overpartitionOddPartsCount 18 =
    Nat.card (Nat.Overpartition 9) +
      2 * (Nat.card (Nat.Overpartition 7) + Nat.card (Nat.Overpartition 1)) := by
  have hs : (Finset.Icc 1 9).filter (fun k => 2 * k ^ 2 ≤ 9) = {1, 2} := by decide
  simpa only [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Nat.reduceMul, Nat.reducePow, Nat.reduceSub]
    using overpartitionOdd_even_eq_sum_overpartition 9

example : overpartitionOddPartsCount 4 =
    Nat.card (Nat.Overpartition 2) + 2 * Nat.card (Nat.Overpartition 0) := by
  have hs : (Finset.Icc 1 2).filter (fun k => 2 * k ^ 2 ≤ 2) = {1} := by decide
  simpa only [hs, Finset.sum_singleton, Nat.reduceMul, Nat.reducePow, Nat.reduceSub]
    using overpartitionOdd_even_eq_sum_overpartition 2

example : overpartitionOddPartsCount 2 = Nat.card (Nat.Overpartition 1) := by
  have hs : (Finset.Icc 1 1).filter (fun k => 2 * k ^ 2 ≤ 1) = ∅ := by decide
  simpa only [hs, Finset.sum_empty, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]
    using overpartitionOdd_even_eq_sum_overpartition 1

end MathlibExtTest.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEvenEqSumOverpartition
