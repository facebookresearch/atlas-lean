/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PrefixMembership

/-! # Tests for the prefix membership problem of a finite group presentation -/

open Cslib.Decidability Cslib.Decidability.PrefixMembership
open Cslib.Decidability.GroupSubsetMembership (Word)

-- For every finite presentation, whatever its relators, the empty word is a yes-instance.
example {n : ℕ} (rels : List (Word n)) : prefixMembership rels [] := by
  rw [prefixMembership_iff, ← FreeGroup.one_eq_mk, map_one]
  exact one_mem _

-- With no relators, a word is a yes-instance exactly when it represents the identity of the free
-- group, for any number of generators.
example {n : ℕ} (w : Word n) :
    prefixMembership ([] : List (Word n)) w ↔ FreeGroup.mk w = 1 := by
  have hrel : relatorSet ([] : List (Word n)) = ∅ := by
    ext x
    simp [mem_relatorSet_iff]
  have hprefixes : {p : Word n | ∃ r ∈ ([] : List (Word n)), p <+: r} = ∅ := by
    ext p
    simp
  rw [prefixMembership_iff, prefixMonoid_def, hprefixes, Set.image_empty, Submonoid.closure_empty,
    Submonoid.mem_bot, PresentedGroup.mk_eq_one_iff, hrel, Subgroup.normalClosure_empty,
    Subgroup.mem_bot]

-- In the presentation `⟨a | a a⟩`, the empty word and the word `a` are yes-instances.
example : prefixMembership ([[(0, true), (0, true)]] : List (Word 1)) [] ∧
    prefixMembership ([[(0, true), (0, true)]] : List (Word 1)) [(0, true)] := by
  refine ⟨?_, ?_⟩
  · rw [prefixMembership_iff, ← FreeGroup.one_eq_mk, map_one]
    exact one_mem _
  · rw [prefixMembership_iff, prefixMonoid_def]
    exact Submonoid.subset_closure
      ⟨[(0, true)], ⟨_, List.mem_singleton_self _, ⟨[(0, true)], rfl⟩⟩, rfl⟩

-- In the presentation `⟨a | a a⟩`, every word is a yes-instance, the word `a⁻¹` included,
-- although no prefix of the relator `a a` is the word `a⁻¹`; and its prefix membership problem
-- is decidable.
example : (∀ w : Word 1, prefixMembership ([[(0, true), (0, true)]] : List (Word 1)) w) ∧
    PrefixMembershipSolvable ([[(0, true), (0, true)]] : List (Word 1)) := by
  set rels : List (Word 1) := [[(0, true), (0, true)]]
  have hgen :
      PresentedGroup.mk (relatorSet rels) (FreeGroup.mk [(0, true)]) ∈ prefixMonoid rels := by
    rw [prefixMonoid_def]
    exact Submonoid.subset_closure
      ⟨[(0, true)], ⟨_, List.mem_singleton_self _, ⟨[(0, true)], rfl⟩⟩, rfl⟩
  have hinv :
      PresentedGroup.mk (relatorSet rels) (FreeGroup.mk [(0, false)]) ∈ prefixMonoid rels := by
    have heq : PresentedGroup.mk (relatorSet rels) (FreeGroup.mk [(0, false)]) =
        PresentedGroup.mk (relatorSet rels) (FreeGroup.mk [(0, true)]) := by
      refine PresentedGroup.mk_eq_mk_of_inv_mul_mem (mem_relatorSet_iff.mpr
        ⟨_, List.mem_singleton_self _, ?_⟩)
      rw [FreeGroup.mk_eq_inv_of, FreeGroup.mk_eq_of, inv_inv, ← FreeGroup.mk_eq_of,
        FreeGroup.mul_mk]
      rfl
    rw [heq]
    exact hgen
  have hall : ∀ w : Word 1, prefixMembership rels w := by
    intro w
    rw [prefixMembership_iff]
    induction w with
    | nil =>
      rw [← FreeGroup.one_eq_mk, map_one]
      exact one_mem _
    | cons x w ih =>
      rw [show x :: w = [x] ++ w from rfl, ← FreeGroup.mul_mk, map_mul]
      refine mul_mem ?_ ih
      obtain ⟨i, b⟩ := x
      rw [Subsingleton.elim i 0]
      cases b
      · exact hinv
      · exact hgen
  refine ⟨hall, ?_⟩
  rw [prefixMembershipSolvable_iff, tm2Decidable_iff_computablePred]
  exact ComputablePred.of_eq
    (Computable.computablePred (p := fun _ : Word 1 ↦ True) (Computable.const true))
    fun w ↦ ⟨fun _ ↦ hall w, fun _ ↦ trivial⟩
