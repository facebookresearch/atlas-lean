/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence

namespace MetaMathlibExt.overpartitionOdd_square_recurrence

-- At zero, the square theta series counts the empty overpartition once.
example : overpartitionOddPartsCount 0 = 1 := by
  simpa using overpartitionOdd_square_recurrence 0

-- The first shift at the endpoint n = 2 contributes the empty overpartition.
private theorem count_two : overpartitionOddPartsCount 2 = 2 := by
  have h := overpartitionOdd_square_recurrence 2
  rw [show ((Finset.Icc 1 2).filter fun k : ℕ => 2 * k ^ 2 ≤ 2) = {1} by decide] at h
  norm_num [overpartitionOddPartsCount_zero, show
    2 ∉ (Finset.Icc 1 2).image (fun m : ℕ => m ^ 2) by decide] at h
  omega

-- The positive square n = 4 contributes both square roots.
private theorem count_four : overpartitionOddPartsCount 4 = 6 := by
  have h := overpartitionOdd_square_recurrence 4
  rw [show ((Finset.Icc 1 4).filter fun k : ℕ => 2 * k ^ 2 ≤ 4) = {1} by decide] at h
  norm_num [count_two, show 4 ∈ (Finset.Icc 1 4).image (fun m : ℕ => m ^ 2) by decide] at h
  omega

-- At n = 8 the second shift first appears, with positive sign.
example : overpartitionOddPartsCount 8 + 2 = 2 * overpartitionOddPartsCount 6 := by
  have h := overpartitionOdd_square_recurrence 8
  rw [show ((Finset.Icc 1 8).filter fun k : ℕ => 2 * k ^ 2 ≤ 8) = {1, 2} by decide] at h
  norm_num [Finset.sum_insert, overpartitionOddPartsCount_zero, show
    8 ∉ (Finset.Icc 1 8).image (fun m : ℕ => m ^ 2) by decide] at h
  omega

private noncomputable def leftSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
    (-1 : ℤ) ^ k.natAbs * (overpartitionOddPartsCount (n - (k * (3 * k + 1) / 2).toNat) : ℤ)

private def rightSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
    (-1 : ℤ) ^ k.natAbs * ((Nat.Partition.oddDistincts (n - (k * (3 * k + 1)).toNat)).card : ℤ)

-- The square recurrence supplies the small counts independently of the pentagonal identity.
private theorem count_one : overpartitionOddPartsCount 1 = 2 := by
  have h := overpartitionOdd_square_recurrence 1
  rw [show ((Finset.Icc 1 1).filter fun k : ℕ => 2 * k ^ 2 ≤ 1) = ∅ by decide] at h
  norm_num at h
  omega

private theorem count_three : overpartitionOddPartsCount 3 = 4 := by
  have h := overpartitionOdd_square_recurrence 3
  rw [show ((Finset.Icc 1 3).filter fun k : ℕ => 2 * k ^ 2 ≤ 3) = {1} by decide] at h
  norm_num [count_one, show 3 ∉ (Finset.Icc 1 3).image (fun m : ℕ => m ^ 2) by decide] at h
  omega

-- At weights zero through four, the odd-part partitions have respectively
-- 1, 2, 2, 4 and 6 overlining choices in total.
example :
    overpartitionOddPartsSeries.coeff 0 = 1 ∧ overpartitionOddPartsSeries.coeff 1 = 2 ∧
    overpartitionOddPartsSeries.coeff 2 = 2 ∧ overpartitionOddPartsSeries.coeff 3 = 4 ∧
    overpartitionOddPartsSeries.coeff 4 = 6 := by
  simp only [coeff_overpartitionOddPartsSeries, overpartitionOddPartsCount_zero,
    count_one, count_two, count_three, count_four]
  norm_num

private theorem oddDistincts_zero : (Nat.Partition.oddDistincts 0).card = 1 := by
  have h : Nat.Partition.oddDistincts 0 = Finset.univ := by
    ext p
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
      Nat.Partition.distincts]
  rw [h, Finset.card_univ, Fintype.card_unique]

private theorem oddDistincts_one : (Nat.Partition.oddDistincts 1).card = 1 := by
  have h : Nat.Partition.oddDistincts 1 = Finset.univ := by
    ext p
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
      Nat.Partition.distincts]
  rw [h, Finset.card_univ, Fintype.card_unique]

-- The only possible odd part at size two is 1, so it would have to occur twice.
private theorem oddDistincts_two : (Nat.Partition.oddDistincts 2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
    Nat.Partition.distincts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hodd, hnodup⟩ := hp
  have hparts : p.parts = Multiset.replicate p.parts.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    have hpos := p.parts_pos hi
    have hle := (Multiset.le_sum_of_mem hi).trans_eq p.parts_sum
    have hne : i ≠ 2 := by
      rintro rfl
      exact hodd 2 hi (by decide)
    omega
  have hc : p.parts.card = 2 := by
    simpa only [p.parts_sum, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (congrArg Multiset.sum hparts).symm
  rw [hparts, hc] at hnodup
  exact (by decide : ¬ (Multiset.replicate 2 (1 : ℕ)).Nodup) hnodup

-- At degree one only the undilated kernel includes a nonzero index.
example : leftSum 1 = 1 := by
  unfold leftSum
  rw [show ((Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((1 : ℕ) : ℤ))) = {-1, 0} by decide]
  norm_num [Finset.sum_insert, count_one, overpartitionOddPartsCount_zero]

example : rightSum 1 = 1 := by
  unfold rightSum
  rw [show ((Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) ≤ ((1 : ℕ) : ℤ))) = {0} by decide]
  norm_num
  exact oddDistincts_one

-- At degree two the undilated kernel has indices -1, 0, 1, while the dilated kernel has -1, 0.
example : leftSum 2 = -1 := by
  unfold leftSum
  rw [show ((Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((2 : ℕ) : ℤ))) = {-1, 0, 1} by decide]
  norm_num [Finset.sum_insert, count_one, count_two, overpartitionOddPartsCount_zero]

example : rightSum 2 = -1 := by
  unfold rightSum
  rw [show ((Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) ≤ ((2 : ℕ) : ℤ))) = {-1, 0} by decide]
  norm_num [Finset.sum_insert]
  change -(↑(Nat.Partition.oddDistincts 0).card : ℤ) + ↑(Nat.Partition.oddDistincts 2).card = -1
  norm_num [oddDistincts_zero, oddDistincts_two]

example : leftSum 2 = rightSum 2 :=
  overpartitionOdd_pentagonal_sum_eq_oddDistincts 2

private def partitionPentagonalSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
    (-1 : ℤ) ^ ((k + 1) / 2).natAbs
      * (Fintype.card (Nat.Partition (n - (k * (3 * k + 1) / 2).toNat)) : ℤ)

-- The empty overpartition and the empty partition each contribute once.
example : (overpartitionOddPartsCount 0 : ℤ) = 1 ∧ partitionPentagonalSum 0 = 1 := by
  constructor
  · norm_num [overpartitionOddPartsCount_zero]
  · decide

-- At degree five the indices -2, -1, 0, 1 contribute -p(0), p(4), p(5), -p(3).
example : partitionPentagonalSum 5 =
    -(1 : ℤ) + Fintype.card (Nat.Partition 4) + Fintype.card (Nat.Partition 5) -
      Fintype.card (Nat.Partition 3) := by
  unfold partitionPentagonalSum
  rw [show ((Finset.Icc (-((5 : ℕ) : ℤ)) (5 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((5 : ℕ) : ℤ))) = {-2, -1, 0, 1} by decide]
  norm_num [Finset.sum_insert, Fintype.card_unique]
  simp only [sub_eq_add_neg, add_assoc]

-- Compute the odd-part count independently using the square recurrence at 1, 3 and 5.
example : (overpartitionOddPartsCount 5 : ℤ) = 8 := by
  have h3 := overpartitionOdd_square_recurrence 3
  have h5 := overpartitionOdd_square_recurrence 5
  rw [show ((Finset.Icc 1 3).filter fun k : ℕ => 2 * k ^ 2 ≤ 3) = {1} by decide] at h3
  rw [show ((Finset.Icc 1 5).filter fun k : ℕ => 2 * k ^ 2 ≤ 5) = {1} by decide] at h5
  norm_num [count_one, show 3 ∉ (Finset.Icc 1 3).image (fun m : ℕ => m ^ 2) by decide] at h3
  norm_num [show 5 ∉ (Finset.Icc 1 5).image (fun m : ℕ => m ^ 2) by decide] at h5
  omega

-- The shift at -1 has positive sign, so both partitions of sizes zero and one contribute.
private theorem partitionPentagonalSum_one : partitionPentagonalSum 1 = 2 := by
  unfold partitionPentagonalSum
  rw [show ((Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter
    (fun k : ℤ => k * (3 * k + 1) / 2 ≤ ((1 : ℕ) : ℤ))) = {-1, 0} by decide]
  norm_num [Finset.sum_insert, Fintype.card_unique]

example : (overpartitionOddPartsCount 1 : ℤ) = 2 :=
  (overpartitionOdd_eq_sum_partition_pentagonal 1).trans partitionPentagonalSum_one

end MetaMathlibExt.overpartitionOdd_square_recurrence

namespace MetaMathlibExt

private def squareTestIndices (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) n).filter (fun j : ℤ => 2 * j ^ 2 ≤ (n : ℤ))

private def distinctEvenSquareSum (n : ℕ) : ℤ :=
  ∑ j ∈ squareTestIndices n,
    (-1 : ℤ) ^ j.natAbs * (distinctEvenPartsCount (n - (2 * j ^ 2).toNat) : ℤ)

private def squareTestWeight (n d : ℕ) : ℤ :=
  ∑ j ∈ squareTestIndices n, if (2 * j ^ 2).toNat = d then (-1 : ℤ) ^ j.natAbs else 0

-- Compute the empty-partition term independently of the recurrence.
private theorem distinctEvenPartsCount_zero_fixture : distinctEvenPartsCount 0 = 1 := by decide

example : distinctEvenSquareSum 0 = 1 := by
  unfold distinctEvenSquareSum
  rw [show squareTestIndices 0 = {0} by decide]
  simp [distinctEvenPartsCount_zero_fixture]

-- Both roots of each nonzero square contribute. The signs at ±1 and ±2 differ.
example : squareTestWeight 8 0 = 1 ∧ squareTestWeight 8 2 = -2 ∧
    squareTestWeight 8 8 = 2 := by decide

-- The recurrence distinguishes a nontriangular degree from a positive triangular degree.
example : distinctEvenSquareSum 2 = 0 :=
  (distinctEvenParts_square_recurrence (n := 2)).trans (by decide)

example : distinctEvenSquareSum 10 = 1 :=
  (distinctEvenParts_square_recurrence (n := 10)).trans (by decide)

end MetaMathlibExt
