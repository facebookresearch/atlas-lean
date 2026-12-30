/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.InvariantPartition
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs

/-!
# Tests for invariant partitions

The partition into singletons, the partition with one part and the partition into orbits are
invariant under every action, and the last is therefore a block system. For the cyclic group of
order `4` acting on `ZMod 4` by translation, whose generator acts as the `4`-cycle `(0 1 2 3)`, the
partition `{{0, 2}, {1, 3}}` is invariant (Milne's Example 4.40(a), with the points renamed), while
`{{0, 2}, {1}, {3}}` is a block system that is not invariant.
-/

open MulAction Multiplicative
open scoped Pointwise

namespace MathlibExtTest.GroupTheory.GroupAction.InvariantPartition

-- The partition into singletons is invariant under every action.
example {G X : Type*} [Group G] [MulAction G X] :
    IsInvariantPartition G (Set.range fun x : X => ({x} : Set X)) := by
  refine isInvariantPartition_iff.2 ⟨⟨?_, fun a => ⟨{a}, ⟨⟨a, rfl⟩, rfl⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨x, hx⟩
    exact Set.singleton_ne_empty x hx
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [Set.mem_singleton_iff.1 hx]
  · rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, Set.smul_set_singleton.symm⟩

-- On a nonempty set, the partition with the single part `X` is invariant under every action.
example {G X : Type*} [Group G] [MulAction G X] [Nonempty X] :
    IsInvariantPartition G {(Set.univ : Set X)} := by
  refine isInvariantPartition_iff.2 ⟨⟨?_, fun a => ⟨Set.univ, ⟨rfl, Set.mem_univ a⟩, ?_⟩⟩, ?_⟩
  · exact fun h => Set.univ_nonempty.ne_empty (Set.mem_singleton_iff.1 h).symm
  · exact fun _ h => h.1
  · rintro g _ rfl
    exact Set.smul_set_univ

-- The orbits of any action form an invariant partition, hence a block system.
example {G X : Type*} [Group G] [MulAction G X] :
    IsBlockSystem G (Set.range fun x : X => orbit G x) :=
  (isInvariantPartition_orbits G X).isBlockSystem

-- Milne's Example 4.40(a), with the points renamed: translation by the cyclic group of order `4`
-- permutes the two parts `{0, 2}` and `{1, 3}` of `ZMod 4`.
example : IsInvariantPartition (Multiplicative (ZMod 4))
    {(({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)), (({1, 3} : Finset (ZMod 4)) : Set (ZMod 4))} := by
  refine isInvariantPartition_iff.2
    ⟨Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_, ?_⟩
  · rw [Set.pairwiseDisjoint_insert]
    refine ⟨Set.pairwiseDisjoint_singleton _ _, fun j hj hne => ?_⟩
    rw [Set.mem_singleton_iff.1 hj]
    exact Finset.disjoint_coe.2 (by decide)
  · intro a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    rw [Finset.mem_coe, Finset.mem_coe]
    revert a
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by simpa using congrArg (0 ∈ ·) h, fun h => by simpa using congrArg (1 ∈ ·) h⟩
  · intro g A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢
    rcases hA with rfl | rfl <;> simp only [← Finset.coe_smul_finset, Finset.coe_inj] <;>
      revert g <;> decide

-- A block system that is not invariant: each of `{0, 2}`, `{1}` and `{3}` is a block, and they
-- partition `ZMod 4`, but translation by `1` takes `{0, 2}` to `{1, 3}`, which is not a part.
example : IsBlockSystem (Multiplicative (ZMod 4))
      {(({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)), {1}, {3}} ∧
    ¬ IsInvariantPartition (Multiplicative (ZMod 4))
      {(({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)), {1}, {3}} := by
  have h1 : ({1} : Set (ZMod 4)) = (({1} : Finset (ZMod 4)) : Set (ZMod 4)) := by simp
  have h3 : ({3} : Set (ZMod 4)) = (({3} : Finset (ZMod 4)) : Set (ZMod 4)) := by simp
  rw [h1, h3]
  refine ⟨⟨Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_, ?_⟩, fun h => ?_⟩
  · simp only [Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and]
    refine ⟨fun j hj _ => ?_, fun j hj _ => ?_⟩
    · rw [hj]
      exact Finset.disjoint_coe.2 (by decide)
    · rcases hj with rfl | rfl <;> exact Finset.disjoint_coe.2 (by decide)
  · intro a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    rw [Finset.mem_coe, Finset.mem_coe, Finset.mem_coe]
    revert a
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa using congrArg (0 ∈ ·) h
    · simpa using congrArg (1 ∈ ·) h
    · simpa using congrArg (3 ∈ ·) h
  · intro B hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl | rfl
    · rw [isBlock_iff_smul_eq_or_disjoint]
      intro g
      simp only [← Finset.coe_smul_finset, Finset.coe_inj, Finset.disjoint_coe]
      revert g
      decide
    · exact Finset.coe_singleton (1 : ZMod 4) ▸ IsBlock.singleton
    · exact Finset.coe_singleton (3 : ZMod 4) ▸ IsBlock.singleton
  · have := (h.2 (ofAdd 1) _).1 (Set.mem_insert _ _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← Finset.coe_smul_finset,
      Finset.coe_inj] at this
    revert this
    decide

end MathlibExtTest.GroupTheory.GroupAction.InvariantPartition
