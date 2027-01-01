/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.IndexNormal

/-!
# Tests for `MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109`
-/

open MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109Wanted

-- The refutation provides a non-abelian finite simple group that satisfies exactly one of the two
-- conditions.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G), IsSimpleGroup G ∧
    (∃ a b : G, a * b ≠ b * a) ∧
    ¬ ((∀ M : Subgroup G, IsCoatom M → IsHallSubgroup M) ↔
      ∀ K : Subgroup G, IsSecondMaximal K → IsPronormal K) :=
  Classical.byContradiction fun h => maximalHallIffSecondMaximalPronormal_refuted
    fun G _ _ hG hab => Classical.byContradiction fun hn => h ⟨G, ‹_›, ‹_›, hG, hab, hn⟩

-- A subgroup is second maximal exactly when a maximal subgroup covers it.
example {G : Type} [Group G] (K : Subgroup G) :
    IsSecondMaximal K ↔ ∃ M : Subgroup G, IsCoatom M ∧ K ⋖ M :=
  Iff.rfl

-- The whole group is not second maximal.
example {G : Type} [Group G] : ¬ IsSecondMaximal (⊤ : Subgroup G) :=
  fun ⟨_, _, h, _⟩ => not_top_lt h

-- The trivial subgroup and the whole group are Hall subgroups.
example {G : Type} [Group G] : IsHallSubgroup (⊥ : Subgroup G) := by
  simp [IsHallSubgroup]

example {G : Type} [Group G] : IsHallSubgroup (⊤ : Subgroup G) := by
  simp [IsHallSubgroup]

/-- The subgroup of order `2` of the cyclic group of order `4`. -/
private def H : Subgroup (Multiplicative (ZMod 4)) := .zpowers (.ofAdd 2)

private lemma card_H : Nat.card H = 2 := by
  rw [H, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

private lemma index_H : H.index = 2 := by
  have h := H.card_mul_index
  rw [card_H, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  omega

-- Its index is not coprime to its order, so it is not a Hall subgroup.
example : ¬ IsHallSubgroup H := by
  rw [IsHallSubgroup, card_H, index_H]
  decide

-- It is maximal and covers the trivial subgroup, which is therefore second maximal.
example : IsSecondMaximal (⊥ : Subgroup (Multiplicative (ZMod 4))) := by
  have : Finite (Multiplicative (ZMod 4)) := .of_equiv _ Multiplicative.ofAdd
  have hlt {L L' : Subgroup (Multiplicative (ZMod 4))} (h : L < L') : Nat.card L < Nat.card L' :=
    lt_of_not_ge fun h' => h.ne (Subgroup.eq_of_le_of_card_ge h.le h')
  refine ⟨H, Subgroup.isCoatom_of_index_prime (by rw [index_H]; decide),
    bot_lt_iff_ne_bot.2 fun h => ?_, fun L h₁ h₂ => ?_⟩
  · have := card_H
    rw [h, Subgroup.card_bot] at this
    omega
  · have h₁ := hlt h₁
    have h₂ := hlt h₂
    rw [Subgroup.card_bot] at h₁
    rw [card_H] at h₂
    omega
