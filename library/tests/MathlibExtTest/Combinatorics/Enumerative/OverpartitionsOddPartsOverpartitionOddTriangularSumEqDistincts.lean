/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddTriangularSumEqDistincts
import Mathlib.Tactic.NormNum

/-!
# Tests for the odd-overpartition triangular and distinct-part pentagonal identity

At degrees three and six, the triangular endpoint has respectively negative and positive
sign. Degree fourteen includes both second integer pentagonal indices, with unequal shifts
and positive signs.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 14 (`integers-2026-A60-thm-14`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace OverpartitionsOddPartsOverpartitionOddTriangularSumEqDistincts

open MetaMathlibExt

example :
    (overpartitionOddPartsCount 3 : ℤ) - overpartitionOddPartsCount 2 - 1 =
      ((Nat.Partition.distincts 3).card : ℤ) - (Nat.Partition.distincts 1).card := by
  have h := overpartitionOdd_triangular_sum_eq_distincts 3
  have hl : (Finset.range (3 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 3) =
      {0, 1, 2} := by decide
  have hr : (Finset.Icc (-3 : ℤ) 3).filter (fun k => k * (3 * k + 1) ≤ 3) =
      {-1, 0} := by decide
  norm_num only [Nat.cast_ofNat] at h
  rw [hl, hr] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  change _ = (-1 : ℤ) * (Nat.Partition.distincts 1).card +
    1 * (Nat.Partition.distincts 3).card at h
  norm_num only [overpartitionOddPartsCount_zero] at h
  omega

example :
    (overpartitionOddPartsCount 6 : ℤ) - overpartitionOddPartsCount 5 -
        overpartitionOddPartsCount 3 + 1 =
      ((Nat.Partition.distincts 6).card : ℤ) - (Nat.Partition.distincts 4).card -
        (Nat.Partition.distincts 2).card := by
  have h := overpartitionOdd_triangular_sum_eq_distincts 6
  have hl : (Finset.range (6 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 6) =
      {0, 1, 2, 3} := by decide
  have hr : (Finset.Icc (-6 : ℤ) 6).filter (fun k => k * (3 * k + 1) ≤ 6) =
      {-1, 0, 1} := by decide
  norm_num only [Nat.cast_ofNat] at h
  rw [hl, hr] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  change _ = (-1 : ℤ) * (Nat.Partition.distincts 4).card +
    (1 * (Nat.Partition.distincts 6).card + (-1) * (Nat.Partition.distincts 2).card) at h
  norm_num only [overpartitionOddPartsCount_zero] at h
  omega

example :
    (overpartitionOddPartsCount 14 : ℤ) - overpartitionOddPartsCount 13 -
        overpartitionOddPartsCount 11 + overpartitionOddPartsCount 8 +
        overpartitionOddPartsCount 4 =
      ((Nat.Partition.distincts 14).card : ℤ) - (Nat.Partition.distincts 12).card -
        (Nat.Partition.distincts 10).card + (Nat.Partition.distincts 4).card +
        (Nat.Partition.distincts 0).card := by
  have h := overpartitionOdd_triangular_sum_eq_distincts 14
  have hl : (Finset.range (14 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 14) =
      {0, 1, 2, 3, 4} := by decide
  have hr : (Finset.Icc (-14 : ℤ) 14).filter (fun k => k * (3 * k + 1) ≤ 14) =
      {-2, -1, 0, 1, 2} := by decide
  norm_num only [Nat.cast_ofNat] at h
  rw [hl, hr] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  change _ = (1 : ℤ) * (Nat.Partition.distincts 4).card +
    ((-1) * (Nat.Partition.distincts 12).card + (1 * (Nat.Partition.distincts 14).card +
      ((-1) * (Nat.Partition.distincts 10).card + 1 * (Nat.Partition.distincts 0).card))) at h
  norm_num only at h
  omega

end OverpartitionsOddPartsOverpartitionOddTriangularSumEqDistincts

end MathlibExtTest.Combinatorics.Enumerative
