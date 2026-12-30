/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Atoms.Finite
import MathlibExt.GroupTheory.CoverAvoidIntersectionCoreKourovka19Problem38

open MathlibExt.GroupTheory.CoverAvoidIntersectionCoreKourovka19Problem38Wanted

/-! The target, unfolded. -/

example {G : Type} [Group G] [Finite G] [hG : Group.IsSolvable G] (H : Subgroup G)
    (hcov : ∀ A B : Subgroup G, IsFrattiniChiefFactor A B → A ≤ H ⊔ B)
    (hav : ∀ A B : Subgroup G, IsComplementedChiefFactor A B → H ⊓ A ≤ B) :
    ∃ x y : G, ∀ g ∈ H, x⁻¹ * g * x ∈ H → y⁻¹ * g * y ∈ H → g ∈ H.normalCore := by
  obtain ⟨x, y, h⟩ := coverAvoidTripleIntersectionCore_holds G hG H hcov hav
  refine ⟨x, y, fun g hg hx hy => h.le ⟨⟨hg, ?_⟩, ?_⟩⟩
  · exact ⟨x⁻¹ * g * x, hx, by simp [mul_assoc]⟩
  · exact ⟨y⁻¹ * g * y, hy, by simp [mul_assoc]⟩

/-! In a finite group no chief factor is both Frattini and complemented. -/

example {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (h : IsFrattiniChiefFactor A B) :
    ¬ IsComplementedChiefFactor A B := by
  rintro ⟨hAB, M, hM, rfl⟩
  rcases eq_top_or_exists_le_coatom M with rfl | ⟨U, hU, hMU⟩
  · exact hAB.2.2.1.ne (by simp)
  · exact hU.1 (top_le_iff.1 (hM ▸ sup_le hMU (h.2 U hU (inf_le_left.trans hMU))))

/-! In the cyclic group of order four, the subgroup `T` of order two gives a Frattini chief factor
`T / 1` and a complemented one `G / T`, and `T` itself satisfies the hypotheses of the theorem. -/

section CyclicFour

private abbrev G := Multiplicative (ZMod 4)

private abbrev t : G := Multiplicative.ofAdd 2

private abbrev T : Subgroup G := Subgroup.zpowers t

private theorem mem_T (g : G) : g ∈ T ↔ g = 1 ∨ g = t := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : t ^ 2 = 1 := by decide
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; simp [zpow_mul, h2]
    · right; simp [zpow_add, zpow_mul, h2]
  · rintro (rfl | rfl)
    · exact T.one_mem
    · exact Subgroup.mem_zpowers t

private theorem cases_subgroup (N : Subgroup G) : N = ⊥ ∨ N = T ∨ N = ⊤ := by
  by_cases h1 : Multiplicative.ofAdd 1 ∈ N
  · right; right
    have h : ∀ g : G, g = Multiplicative.ofAdd (1 : ZMod 4) ^ (Multiplicative.toAdd g).val := by
      decide
    exact eq_top_iff.2 fun g _ => h g ▸ N.pow_mem h1 _
  have h3 : Multiplicative.ofAdd 3 ∉ N := fun h => h1 (by
    have := N.inv_mem h
    rwa [show (Multiplicative.ofAdd (3 : ZMod 4))⁻¹ = Multiplicative.ofAdd 1 by decide] at this)
  have key (g : G) (hg : g ∈ N) : g = 1 ∨ g = t := by
    have h : ∀ g : G, g = 1 ∨ g = t ∨ g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 3 := by
      decide
    rcases h g with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hg) h1
    · exact absurd (h ▸ hg) h3
  by_cases h2 : t ∈ N
  · right; left
    refine le_antisymm (fun g hg => (mem_T g).2 (key g hg)) (Subgroup.zpowers_le.2 h2)
  · left
    refine le_bot_iff.1 fun g hg => ?_
    rcases key g hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact absurd hg h2

private theorem T_ne_bot : T ≠ ⊥ := by
  rw [Ne, Subgroup.zpowers_eq_bot]; decide

private theorem T_ne_top : T ≠ ⊤ := fun h => by
  have := (mem_T (Multiplicative.ofAdd 1)).1 (h ▸ Subgroup.mem_top _)
  revert this; decide

example : IsFrattiniChiefFactor T ⊥ := by
  refine ⟨⟨inferInstance, inferInstance, bot_lt_iff_ne_bot.2 T_ne_bot, fun N _ _ hN => ?_⟩,
    fun M hM _ => ?_⟩
  · rcases cases_subgroup N with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (top_le_iff.1 (h ▸ hN)) T_ne_top
  · rcases cases_subgroup M with rfl | rfl | rfl
    · exact absurd (hM.2 T (bot_lt_iff_ne_bot.2 T_ne_bot)) T_ne_top
    · exact le_rfl
    · exact le_top

example : IsComplementedChiefFactor (⊤ : Subgroup G) T := by
  refine ⟨⟨inferInstance, inferInstance, lt_top_iff_ne_top.2 T_ne_top, fun N _ hN _ => ?_⟩,
    T, sup_top_eq T, inf_top_eq T⟩
  rcases cases_subgroup N with h | h | h
  · exact absurd (le_bot_iff.1 (h ▸ hN)) T_ne_bot
  · exact Or.inl h
  · exact Or.inr h

end CyclicFour
