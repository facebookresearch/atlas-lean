/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingGroupPermutableSubgroupsKourovka17Problem37
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

open MathlibExt.GroupTheory.AlternatingGroupPermutableSubgroupsKourovka17Problem37Wanted
open Equiv Equiv.Perm
open scoped Pointwise

-- Normal subgroups are permutable, in particular the trivial subgroup and the whole group.
private theorem isGPermutable_of_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    IsGPermutable N := fun B =>
  ⟨1, by rw [← Subgroup.normal_mul, ← Subgroup.mul_normal, sup_comm]⟩

example {G : Type*} [Group G] : IsGPermutable (⊥ : Subgroup G) := isGPermutable_of_normal ⊥

example {G : Type*} [Group G] : IsGPermutable (⊤ : Subgroup G) := isGPermutable_of_normal ⊤

-- A lower bound on the degree is needed: the Klein four-group is permutable in `A₄`.
example : ¬ ∀ A : Subgroup (alternatingGroup (Fin 4)), IsGPermutable A → A = ⊥ ∨ A = ⊤ := by
  intro h
  have hn := alternatingGroup.normal_kleinFour (α := Fin 4) (by simp)
  have h4 := alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)
  rcases h _ (isGPermutable_of_normal (alternatingGroup.kleinFour (Fin 4))) with h | h
  · rw [h, Subgroup.card_bot] at h4
    omega
  · rw [h, Subgroup.card_top, nat_card_alternatingGroup, Nat.card_fin] at h4
    exact absurd h4 (by decide)

private def threeCycle : alternatingGroup (Fin 4) :=
  ⟨swap 0 1 * swap 1 2, mem_alternatingGroup.2 (by decide)⟩

private def doubleSwap : alternatingGroup (Fin 4) :=
  ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.2 (by decide)⟩

-- The definition is not vacuous: a subgroup of order three of `A₄` is not permutable, because it
-- commutes with no conjugate of a subgroup of order two.
example : ¬ IsGPermutable (Subgroup.zpowers threeCycle) := by
  intro h
  obtain ⟨x, hx⟩ := h (Subgroup.zpowers doubleSwap)
  rw [MonoidHom.map_zpowers] at hx
  have h1 : threeCycle * (x * doubleSwap * x⁻¹) ∈
      (Subgroup.zpowers threeCycle : Set (alternatingGroup (Fin 4))) *
        (Subgroup.zpowers ((MulAut.conj x).toMonoidHom doubleSwap) :
          Set (alternatingGroup (Fin 4))) :=
    ⟨_, Subgroup.mem_zpowers _, _, Subgroup.mem_zpowers _, rfl⟩
  rw [hx] at h1
  obtain ⟨b, hb, a, ha, hba⟩ := h1
  have hb' : b = 1 ∨ b = x * doubleSwap * x⁻¹ := by
    obtain ⟨k, rfl⟩ := hb
    have h2 : ((MulAut.conj x).toMonoidHom doubleSwap) ^ (2 : ℤ) = 1 := by
      rw [← map_zpow, show doubleSwap ^ (2 : ℤ) = 1 by decide, map_one]
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]; rfl
  have ha' : a = 1 ∨ a = threeCycle ∨ a = threeCycle ^ 2 := by
    obtain ⟨k, rfl⟩ := ha
    have h3 : threeCycle ^ (3 : ℤ) = 1 := by decide
    have hk : threeCycle ^ k = threeCycle ^ (k % 3) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 3, zpow_add, zpow_mul, h3, one_zpow, one_mul]
    simp only [hk]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (Or.inl (zpow_one _))
    · exact Or.inr (Or.inr rfl)
  have key : ∀ x : alternatingGroup (Fin 4), ∀ b ∈ [1, x * doubleSwap * x⁻¹],
      ∀ a ∈ [1, threeCycle, threeCycle ^ 2], b * a ≠ threeCycle * (x * doubleSwap * x⁻¹) := by
    decide +kernel
  exact key x b (by simpa using hb') a (by simpa using ha') hba

-- For large degree every proper nontrivial subgroup fails to commute with some class of subgroups.
example : ∃ n : ℕ, ∀ m > n, ∀ A : Subgroup (alternatingGroup (Fin m)), A ≠ ⊥ → A ≠ ⊤ →
    ∃ B : Subgroup (alternatingGroup (Fin m)), ∀ x : alternatingGroup (Fin m),
      (A : Set (alternatingGroup (Fin m))) * (B.map (MulAut.conj x).toMonoidHom : Set _) ≠
        (B.map (MulAut.conj x).toMonoidHom : Set _) * (A : Set (alternatingGroup (Fin m))) := by
  obtain ⟨n, hn⟩ := alternatingGroupNoProperPermutableSubgroups_holds
  refine ⟨n, fun m hm A h1 h2 => ?_⟩
  by_contra! h
  exact (hn m hm A h).elim h1 h2
