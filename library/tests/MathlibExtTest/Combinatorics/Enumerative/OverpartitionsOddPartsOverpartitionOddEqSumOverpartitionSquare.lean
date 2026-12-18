/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEqSumOverpartitionSquare
import Mathlib.Tactic.NormNum

/-!
# Tests for the odd-part overpartition square identity

The examples distinguish overpartitions from partitions and check the negative
contributions at `±1` and the positive contributions at the boundary `±2`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 8 (`integers-2026-A60-thm-8`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace OverpartitionsOddPartsOverpartitionOddEqSumOverpartitionSquare

open MetaMathlibExt

example : Nat.card (Nat.Overpartition 1) = 2 ∧ Fintype.card (Nat.Partition 1) = 1 := by
  classical
  have h := overpartitionOdd_eq_sum_overpartition_square 1
  rw [show ((Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter fun k : ℤ =>
    2 * k ^ 2 ≤ ((1 : ℕ) : ℤ)) = {0} by decide] at h
  norm_num only [Finset.sum_singleton, Int.toNat, one_mul] at h
  have ho := overpartitionOdd_square_recurrence 1
  rw [show ((Finset.Icc 1 1).filter fun k : ℕ => 2 * k ^ 2 ≤ 1) = ∅ by decide] at ho
  norm_num at ho
  constructor
  · omega
  · exact Fintype.card_unique

example : Nat.card (Nat.Overpartition 2) = overpartitionOddPartsCount 2 + 2 := by
  classical
  have hz := overpartitionOdd_eq_sum_overpartition_square 0
  rw [show ((Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter fun k : ℤ =>
    2 * k ^ 2 ≤ ((0 : ℕ) : ℤ)) = {0} by decide] at hz
  norm_num only [Finset.sum_singleton, overpartitionOddPartsCount_zero, Int.toNat,
    one_mul] at hz
  have h := overpartitionOdd_eq_sum_overpartition_square 2
  rw [show ((Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).filter fun k : ℤ =>
    2 * k ^ 2 ≤ ((2 : ℕ) : ℤ)) = {-1, 0, 1} by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  norm_num only [Int.toNat, one_mul, neg_one_mul] at h
  omega

example : overpartitionOddPartsCount 8 + 2 * Nat.card (Nat.Overpartition 6) =
    Nat.card (Nat.Overpartition 8) + 2 := by
  classical
  have hz := overpartitionOdd_eq_sum_overpartition_square 0
  rw [show ((Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter fun k : ℤ =>
    2 * k ^ 2 ≤ ((0 : ℕ) : ℤ)) = {0} by decide] at hz
  norm_num only [Finset.sum_singleton, overpartitionOddPartsCount_zero, Int.toNat,
    one_mul] at hz
  have h := overpartitionOdd_eq_sum_overpartition_square 8
  rw [show ((Finset.Icc (-((8 : ℕ) : ℤ)) (8 : ℕ)).filter fun k : ℤ =>
    2 * k ^ 2 ≤ ((8 : ℕ) : ℤ)) = {-2, -1, 0, 1, 2}
    by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  norm_num only [Int.toNat, one_mul, neg_one_mul] at h
  omega

end OverpartitionsOddPartsOverpartitionOddEqSumOverpartitionSquare
end MathlibExtTest.Combinatorics.Enumerative
