/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierStrongSparsePartitionCount

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

private def restrictedParts (n l : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ (Even x → x ≤ 2 * l))

private theorem indiscrete_mem_restrictedParts {n l : ℕ} (hn : n ≠ 0) :
    Nat.Partition.indiscrete n ∈ restrictedParts n l ↔
      ¬ (2 ≤ n ∧ n ≤ l) ∧ (Even n → n ≤ 2 * l) := by
  simp [restrictedParts, Nat.Partition.restricted, Nat.Partition.indiscrete_parts hn]

-- The singleton at maximum one corresponds to the empty partition.
example : partitionNoSmallNoEvenCount 0 1 = 1 := by
  rw [← stronglySparseStrongCount_eq_noSmallNoEven 1 1 (by decide) (by decide)]
  exact stronglySparseStrongCount_eq_one 1 1 (by decide) (by decide)

-- A singleton even part at the threshold is allowed, but a small part is not.
example : Nat.Partition.indiscrete 4 ∈ restrictedParts 4 2 ∧
    Nat.Partition.indiscrete 2 ∉ restrictedParts 2 2 := by
  rw [indiscrete_mem_restrictedParts (by decide), indiscrete_mem_restrictedParts (by decide)]
  decide

-- Above the threshold, the odd part 5 is allowed and the even part 6 is not.
example : Nat.Partition.indiscrete 5 ∈ restrictedParts 5 2 ∧
    Nat.Partition.indiscrete 6 ∉ restrictedParts 6 2 := by
  rw [indiscrete_mem_restrictedParts (by decide), indiscrete_mem_restrictedParts (by decide)]
  decide

-- The root 3 can occur twice, with the same weight as the excluded part 6.
example : Nat.Partition.ofSums 6 ({3, 3} : Multiset ℕ) (by decide) ∈ restrictedParts 6 2 := by
  simp only [restrictedParts, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.Partition.ofSums_parts, Multiset.mem_filter]
  intro x hx
  have : x = 3 := by simpa using hx.1
  subst x
  decide

-- At weight six the non-one part multisets are {}, {3}, {3, 3}, {4}, and {5}.
example : partitionNoSmallNoEvenCount 6 2 = 5 := by
  rw [← stronglySparseStrongCount_eq_noSmallNoEven 7 2 (by decide) (by decide),
    stronglySparseStrongCount_eq_sum 7 2 (by decide)]
  simp_rw [partitionDistinctMinPartCount_eq_card_powerset]
  decide
