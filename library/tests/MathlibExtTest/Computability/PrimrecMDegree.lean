/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Computability.PrimrecMDegree

/-! # Tests for primitive recursive m-reducibility and the primitive recursive m-degrees

The examples probe the join on small sets, the two sets `∅` and `ℕ` left out of `C^pr_m`, and the
least element of `C^pr_m` at a singleton other than `{0}`.
-/

namespace MathlibExtTest.Computability.PrimrecMDegree

open MetaMathlibExt

-- The set `{5}` is primitive recursive.
private theorem primrecPred_mem_singleton_five : PrimrecPred (· ∈ ({5} : Set ℕ)) :=
  (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 5)).of_eq fun _ ↦ by simp

-- The set `{5}` is neither `∅` nor `ℕ`.
private theorem singleton_five_ne_univ : ({5} : Set ℕ) ≠ Set.univ := fun h ↦ by
  have : (0 : ℕ) ∈ ({5} : Set ℕ) := h ▸ Set.mem_univ 0
  simp at this

-- The even elements of a join come from the first set: `6 = 2 * 3` with `3 ∈ {3}`.
example : 6 ∈ primrecJoin ({3} : Set ℕ) ∅ := by
  rw [show (6 : ℕ) = 2 * 3 from rfl]
  exact two_mul_mem_primrecJoin.2 rfl

-- The odd elements come from the second set, here empty: `7 = 2 * 3 + 1`.
example : 7 ∉ primrecJoin ({3} : Set ℕ) ∅ := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, two_mul_add_one_mem_primrecJoin]
  exact Set.notMem_empty 3

-- A set with an element does not reduce to `∅`, so `∅` has a degree of its own.
example : ¬ PrimrecMReducible ({0} : Set ℕ) ∅ := by
  rw [primrecMReducible_iff]
  rintro ⟨f, -, hf⟩
  exact (hf 0).1 rfl

-- A set that misses an element does not reduce to `ℕ`, so `ℕ` has a degree of its own.
example : ¬ PrimrecMReducible ({0} : Set ℕ) Set.univ := by
  rw [primrecMReducible_iff]
  rintro ⟨f, -, hf⟩
  have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := (hf 1).2 (Set.mem_univ _)
  simp at h1

-- `ℕ` reduces to `{0}` by the constant map to `0`. A constant map reduces only `∅` or `ℕ`, as
-- its preimage of any set is `∅` or `ℕ`.
example : PrimrecMReducible (Set.univ : Set ℕ) {0} :=
  primrecMReducible_iff.2 ⟨fun _ ↦ 0, Primrec.const 0, fun _ ↦ by simp⟩

-- The least element of `C^pr_m` is also the degree of `{5}`, a primitive recursive set other than
-- `∅` and `ℕ`.
example : ((⊥ : ComputablePrimrecMDegree) : PrimrecMDegree) = PrimrecMDegree.of {5} :=
  (ComputablePrimrecMDegree.coe_bot_eq_of_iff _).2
    ⟨primrecPred_mem_singleton_five, Set.singleton_ne_empty 5, singleton_five_ne_univ⟩

-- So `{0}` and `{5}` reduce to each other.
example : PrimrecMReducible ({0} : Set ℕ) {5} ∧ PrimrecMReducible ({5} : Set ℕ) {0} :=
  ⟨PrimrecMReducible.of_primrecPred primrecPred_mem_singleton_zero (Set.singleton_ne_empty 5)
      singleton_five_ne_univ,
    PrimrecMReducible.of_primrecPred primrecPred_mem_singleton_five (Set.singleton_ne_empty 0)
      fun h ↦ by
        have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ 1
        simp at this⟩

-- The join of two degrees bounds both.
example (A B : Set ℕ) :
    PrimrecMDegree.of A ≤ PrimrecMDegree.of (primrecJoin A B) ∧
      PrimrecMDegree.of B ≤ PrimrecMDegree.of (primrecJoin A B) := by
  rw [← PrimrecMDegree.of_sup_of]
  exact ⟨le_sup_left, le_sup_right⟩

-- `b ∧ c = 0` holds when `b` is the least element.
example (c : ComputablePrimrecMDegree) : ComputablePrimrecMDegree.MeetIsZero ⊥ c :=
  ComputablePrimrecMDegree.meetIsZero_iff.2 fun _ hd _ ↦ le_bot_iff.1 hd

-- `⊥` and any `c` have `⊥ ∧ c = 0`, so they are disjoint.
example (c : ComputablePrimrecMDegree) : Disjoint (⊥ : ComputablePrimrecMDegree) c :=
  ComputablePrimrecMDegree.meetIsZero_iff_disjoint.1
    (ComputablePrimrecMDegree.meetIsZero_iff.2 fun _ hd _ ↦ le_bot_iff.1 hd)

end MathlibExtTest.Computability.PrimrecMDegree
