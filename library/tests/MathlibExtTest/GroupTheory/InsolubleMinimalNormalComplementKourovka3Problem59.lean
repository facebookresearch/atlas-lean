/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InsolubleMinimalNormalComplementKourovka3Problem59
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
open MathlibExt.GroupTheory.InsolubleMinimalNormalComplementKourovka3Problem59Wanted

-- The factor `A₅` of `A₅ × C₃` satisfies the hypotheses of the theorem, although its order 60 is
-- not coprime to its index 3.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
    IsMinimalNormal H ∧ ¬ Group.IsSolvable H ∧
      (∀ p : ℕ, p.Prime → p ∣ H.index → ∀ P : Sylow p H, IsCyclic P) ∧
      ¬ (Nat.card H).Coprime H.index := by
  let ι := MonoidHom.inl (alternatingGroup (Fin 5)) (Multiplicative (ZMod 3))
  have hι : Function.Injective ι := fun _ _ h => congrArg Prod.fst h
  have hcard : Nat.card ι.range = 60 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hι).toEquiv, nat_card_alternatingGroup,
      Nat.card_fin]
    decide
  have hindex : ι.range.index = 3 := by
    have h := ι.range.card_mul_index
    rw [hcard, Nat.card_prod, nat_card_alternatingGroup, Nat.card_fin,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      show Nat.factorial 5 / 2 * 3 = 180 by decide] at h
    omega
  have hsimple := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have hperfect : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  refine ⟨_, _, inferInstance, ι.range, ⟨⟨?_⟩, fun h => ?_, fun N hN hle => ?_⟩, fun h => ?_,
    fun p hp hpi P => ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ g
    exact ⟨g.1 * a * g.1⁻¹, Prod.ext rfl (by simp [ι])⟩
  · rw [h, Subgroup.card_bot] at hcard
    omega
  · rw [← Subgroup.map_comap_eq_self hle, MonoidHom.range_eq_map]
    exact (hsimple.eq_bot_or_eq_top_of_normal (N.comap ι)).imp
      (fun h => by rw [h, Subgroup.map_bot]) fun h => by rw [h]
  · exact Group.IsPerfect.not_isSolvable (alternatingGroup (Fin 5))
      (Group.isSolvable_of_isSolvable_injective (MonoidHom.rangeRestrict_injective_iff.mpr hι))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hindex ▸ hpi)
    have : Fact (Nat.Prime 3) := ⟨hp⟩
    refine isCyclic_of_prime_card (p := 3) ?_
    rw [P.card_eq_multiplicity, hcard]
    change 3 ^ (3 * 20).factorization 3 = 3
    rw [Nat.factorization_mul_apply_of_coprime (by decide), hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
    decide
  · rw [hcard, hindex]
    decide

-- The hypothesis of insolubility cannot be dropped: the subgroup of order two of `C₄` is minimal
-- normal and cyclic, but has no complement.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G), IsMinimalNormal H ∧
    (∀ p : ℕ, p.Prime → p ∣ H.index → ∀ P : Sylow p H, IsCyclic P) ∧
      ¬ ∃ K : Subgroup G, H.IsComplement' K := by
  let H := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hbot : H ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hcard
    omega
  refine ⟨_, _, inferInstance, H, ⟨inferInstance, hbot, fun N _ hN => ?_⟩,
    fun _ _ _ _ => inferInstance, fun ⟨K, hK⟩ => hbot ?_⟩
  · have : Fact (Nat.card H).Prime := ⟨hcard ▸ Nat.prime_two⟩
    rcases (N.subgroupOf H).eq_bot_or_eq_top_of_prime_card with h | h
    · exact .inl ((Subgroup.subgroupOf_eq_bot.mp h).eq_bot_of_le hN)
    · exact .inr (le_antisymm hN (Subgroup.subgroupOf_eq_top.mp h))
  · have hK2 : Nat.card K = 2 := by
      have h := hK.card_mul_card
      rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
      omega
    obtain rfl : H = K := IsCyclic.subgroup_eq_iff_card_eq.mpr (hcard.trans hK2.symm)
    exact disjoint_self.mp hK.disjoint

example : insolubleMinimalNormalComplemented := insolubleMinimalNormalComplemented_holds
