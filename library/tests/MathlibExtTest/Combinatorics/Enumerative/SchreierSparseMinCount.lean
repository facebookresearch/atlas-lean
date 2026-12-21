/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

-- For computation, express sparsity as the inequality on each consecutive triple.
private theorem count_by_triples (n m : ℕ) :
    schreierSparseMinCount n m = ((Finset.Icc m n).powerset.filter (fun F =>
      (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a < b → b < c →
        (∀ x ∈ F, a < x → b ≤ x) → (∀ x ∈ F, b < x → c ≤ x) → b - a ≤ c - b) ∧
      n ∈ F ∧ m ∈ F ∧ F.card ≤ m)).card := by
  rw [schreierSparseMinCount_eq_card_filter]
  apply congrArg Finset.card
  ext F
  refine Finset.mem_filter.trans ?_
  simp only [Finset.mem_filter, IsSparse]

-- The only set at maximum 4 and minimum 3 is {3,4}.
example : schreierSparseMinCount 4 3 = 1 := by
  rw [count_by_triples]
  decide +kernel

-- No set with maximum 4 has minimum zero.
example : schreierSparseMinCount 4 0 = 0 := by
  rw [count_by_triples]
  decide +kernel

-- The only partition of 3 with two parts is {1,2}.
example : partitionExactCount 3 2 = 1 := by
  unfold partitionExactCount
  let target : Nat.Partition 3 := ⟨{1, 2}, by simp, by decide⟩
  apply Finset.card_eq_one.mpr
  refine ⟨target, ?_⟩
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hP
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hP
    have ha : 0 < a := P.parts_pos (by rw [hab]; simp)
    have hb : 0 < b := P.parts_pos (by rw [hab]; simp)
    have hs : a + b = 3 := by simpa [hab] using P.parts_sum
    apply Nat.Partition.ext
    change P.parts = ({1, 2} : Multiset ℕ)
    rw [hab]
    have h : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.pair_comm _ _
  · rintro rfl
    rfl

-- The smallest maximum allows just the singleton and the empty partition, respectively.
example : schreierSparseMinCount 1 1 = 1 := by
  rw [count_by_triples]
  decide +kernel

example : partitionExactCount 0 0 = 1 := by
  unfold partitionExactCount
  decide +kernel

example : schreierSparseMinCount 4 3 = partitionExactCount 3 2 :=
  schreierSparseMinCount_eq 2 4 (by decide)
