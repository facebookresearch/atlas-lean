/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RNTildeGroupNormalSubgroupKourovka8Problem17
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Tests for normal subgroups of R̃N-groups (Kourovka Notebook Problem 8.17)

Commutative groups are `RN`-groups and `R̃N`-groups, the alternating group of degree five is
neither, and the refutation gives an `R̃N`-group with a normal subgroup which is not an `R̃N`-group.
-/

open MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted
open MathlibExt.GroupTheory.RNTildeGroupNormalSubgroupKourovka8Problem17Wanted
open Subgroup

private theorem isRNGroup_of_comm (G : Type) [CommGroup G] : IsRNGroup G := by
  let K : ℕ → Subgroup G
    | 0 => ⊤
    | _ + 1 => ⊥
  refine ⟨_, IsNormalSystem.of_antitone K (antitone_nat_of_succ_le fun _ ↦ bot_le) rfl
    fun _ ↦ inferInstance, fun A _ _ _ _ _ x _ y _ ↦ ?_⟩
  rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]
  exact A.one_mem

example : IsRNGroup (Multiplicative ℤ) := isRNGroup_of_comm _

example (G : Type) [CommGroup G] : IsRNTildeGroup G := fun _ _ ↦ isRNGroup_of_comm _

private theorem mul_comm_of_isRNGroup {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (h : IsRNGroup G) (x y : G) : x * y = y * x := by
  obtain ⟨S, ⟨-, hS, hnormal⟩, hab⟩ := h
  have hbot : ⊥ ∈ S := by simpa using (hS ∅ (Set.empty_subset S)).1
  have htop : ⊤ ∈ S := by simpa using (hS ∅ (Set.empty_subset S)).2
  obtain ⟨A, hA, hmax⟩ := (Set.toFinite {A ∈ S | A ≠ ⊤}).exists_maximal ⟨⊥, hbot, bot_ne_top⟩
  have hjump : ∀ C ∈ S, ¬ (A < C ∧ C < ⊤) := fun C hC h ↦
    h.1.not_ge (hmax ⟨hC, h.2.ne⟩ h.1.le)
  have hA' : A.Normal := normalizer_eq_top_iff.1 (top_unique
    ((normal_subgroupOf_iff_le_normalizer le_top).1 (hnormal A hA.1 ⊤ htop hA.2.lt_top hjump)))
  have hxy := hab A hA.1 ⊤ htop hA.2.lt_top hjump x trivial y trivial
  rwa [hA'.eq_bot_or_eq_top.resolve_right hA.2, mem_bot, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at hxy

private theorem not_isRNGroup_of_mulEquiv {G : Type} [Group G]
    (e : G ≃* alternatingGroup (Fin 5)) : ¬ IsRNGroup G := fun h ↦ by
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have := e.isSimpleGroup
  have := Finite.of_equiv _ e.symm.toEquiv
  have : IsMulCommutative (alternatingGroup (Fin 5)) :=
    ⟨⟨fun x y ↦ e.symm.injective (by simpa using mul_comm_of_isRNGroup h (e.symm x) (e.symm y))⟩⟩
  simpa using alternatingGroup.isMulCommutative_iff_card_le_three.1 this

example : ¬ IsRNGroup (alternatingGroup (Fin 5)) := not_isRNGroup_of_mulEquiv (.refl _)

example : ¬ IsRNTildeGroup (alternatingGroup (Fin 5)) := fun h ↦
  not_isRNGroup_of_mulEquiv QuotientGroup.quotientBot (h ⊥ inferInstance)

example : ¬ rnTildeClosedUnderNormalSubgroups := rnTildeClosedUnderNormalSubgroups_refuted

example : ∃ (G : Type) (_ : Group G) (N : Subgroup G),
    N.Normal ∧ IsRNTildeGroup G ∧ ¬ IsRNTildeGroup N := by
  by_contra! h
  exact rnTildeClosedUnderNormalSubgroups_refuted fun G _ hG N hN ↦ h G ‹_› N hN hG
