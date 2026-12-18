/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import MathlibExt.NumberTheory.GeneralizedTauPartitionSum
import MathlibExt.NumberTheory.NineRegularPartitionIteration

/-!
# Tests for 9-regular partition congruences

## References

- The proof of `univ_eq_partitionsThree` adapts the partition-cardinality recurrence argument
  in `univ_eq_partitionsFive` from `MathlibExtTest.NumberTheory.RamanujanTauModTwentyFive`.
-/

namespace MetaMathlibExt.card_nine_regular_iterate_modEq

private abbrev regularCount (n : ℕ) : ℤ := (Nat.Partition.restricted n (¬ 9 ∣ ·)).card

-- The least positive input gives the congruence at 5 and 1.
example : regularCount 5 ≡ regularCount 1 [ZMOD 3] :=
  card_nine_regular_four_mul_add_one_modEq (n := 1) (hn := by decide)

-- At the next input the larger partition size reaches the first forbidden part size.
example : regularCount 9 ≡ regularCount 2 [ZMOD 3] :=
  card_nine_regular_four_mul_add_one_modEq (n := 2) (hn := by decide)

-- At s = 1 the three residue classes start with the partitions of 1, 2, and 3.
example : regularCount 1 ≡ 1 [ZMOD 3] ∧ regularCount 2 ≡ 2 [ZMOD 3] ∧
    regularCount 3 ≡ 0 [ZMOD 3] :=
  (card_nine_regular_iterate_modEq (r := 1) (s := 1) (hr := by decide) (hs := by decide)).2

-- Two iterations carry 4 to 69, and the three initial values to 21, 37, and 53.
example : regularCount 69 ≡ regularCount 4 [ZMOD 3] ∧ regularCount 21 ≡ 1 [ZMOD 3] ∧
    regularCount 37 ≡ 2 [ZMOD 3] ∧ regularCount 53 ≡ 0 [ZMOD 3] :=
  card_nine_regular_iterate_modEq (r := 4) (s := 3) (hr := by decide) (hs := by decide)

end MetaMathlibExt.card_nine_regular_iterate_modEq

namespace MetaMathlibExt

private def partitionsThree : Finset (Nat.Partition 3) :=
  {⟨{3}, by simp, by decide⟩, ⟨{2, 1}, by simp, by decide⟩,
    ⟨{1, 1, 1}, by simp, by decide⟩}

private theorem univ_eq_partitionsThree : Finset.univ = partitionsThree := by
  have h₂ := Nat.Partition.mul_card_eq_sum 2
  simp [show Finset.Icc 1 2 = {1, 2} by decide] at h₂
  have c₂ : Fintype.card (Nat.Partition 2) = 2 := by omega
  have h₃ := Nat.Partition.mul_card_eq_sum 3
  simp [show Finset.Icc 1 3 = {1, 2, 3} by decide, c₂] at h₃
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, show partitionsThree.card = 3 by decide +kernel]
  omega

-- Evaluate the Euler-product coefficient by its finite partition expansion.
-- For n = 1 the contribution is -24; for n = 3 it is -24 + 576 - 2024.
example : generalizedTau 24 2 ≡ 0 [ZMOD 3] := by
  have hτ : generalizedTau 24 2 = -24 := by
    change generalizedTau ((24 : ℕ) : ℤ) (1 + 1) = -24
    rw [(generalizedTau_succ_eq_partition_sum 24 (by decide) 1).1]
    have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {⟨{1}, by simp, by decide⟩} := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Nat.Partition.ext (Nat.Partition.partition_one_parts p)
    rw [huniv]
    decide +kernel
  rw [hτ]
  decide

example : generalizedTau 24 4 ≡
    ((Nat.Partition.restricted 1 (¬ 9 ∣ ·)).card : ℤ) [ZMOD 3] := by
  have hτ : generalizedTau 24 4 = -1472 := by
    change generalizedTau ((24 : ℕ) : ℤ) (3 + 1) = -1472
    rw [(generalizedTau_succ_eq_partition_sum 24 (by decide) 3).1, univ_eq_partitionsThree]
    decide +kernel
  have hR : (Nat.Partition.restricted 1 (¬ 9 ∣ ·)).card = 1 := by
    rw [Nat.Partition.restricted, Finset.filter_true_of_mem, Finset.card_univ,
      Fintype.card_unique]
    intro p _ a ha
    simp only [Nat.Partition.partition_one_parts, Multiset.mem_singleton] at ha
    subst a
    decide
  rw [hτ, hR]
  decide

-- Client example in the branch 3 ∣ n.
example : generalizedTau 24 4 ≡
    ((Nat.Partition.restricted 1 (¬ 9 ∣ ·)).card : ℤ) [ZMOD 3] := by
  simpa using ramanujanTau_succ_modEq_nine_regular 3 (by decide)

end MetaMathlibExt
