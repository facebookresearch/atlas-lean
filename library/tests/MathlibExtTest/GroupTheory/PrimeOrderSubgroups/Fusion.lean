/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InfiniteGroupPrimeOrderSubgroupsKourovka2Problem73
import MathlibExt.GroupTheory.PrimeOrderSubgroups.Fusion

/-!
# Tarski monsters in which elements of equal order are conjugate up to powers
-/

open PrimeOrderSubgroups
open MathlibExt.GroupTheory.InfiniteGroupPrimeOrderSubgroupsKourovka2Problem73Wanted

/-- The proper nontrivial subgroups of the group have prime order. -/
example : infiniteGroupWithPrimeOrderSubgroupsExists := by
  obtain ⟨T, _, hG, ⟨a, b, hab⟩, hfin, -⟩ := exists_tarskiMonster_isConj_pow
  refine ⟨T, inferInstance, hG.infinite hab, fun H hbot htop => ?_⟩
  have := hfin H htop
  obtain ⟨t, ht⟩ := Good.of_finite _ H rfl (hG.subgroup H)
  have ht1 : t ≠ 1 := by
    rintro rfl
    refine hbot ((Subgroup.eq_bot_iff_forall H).2 fun x hx => ?_)
    obtain ⟨i, hi⟩ := ht ⟨x, hx⟩
    simpa using (congrArg Subtype.val hi).symm
  rw [← orderOf_eq_card_of_forall_mem_zpowers ht]
  exact ((hG.subgroup H).prime t ht1 (isOfFinOrder_of_finite t)).1

/-- Two proper subgroups of the group are conjugate if they have the same order. -/
example : ∃ (T : Type) (_ : Group T), Infinite T ∧ ∀ H K : Subgroup T, H ≠ ⊤ → K ≠ ⊤ →
    Nat.card H = Nat.card K → ∃ g : T, H.map (MulAut.conj g).toMonoidHom = K := by
  obtain ⟨T, _, hG, ⟨a, b, hab⟩, hfin, hconj⟩ := exists_tarskiMonster_isConj_pow
  refine ⟨T, inferInstance, hG.infinite hab, fun H K hH hK hcard => ?_⟩
  have := hfin H hH
  have := hfin K hK
  obtain ⟨s, hs⟩ := Good.of_finite _ H rfl (hG.subgroup H)
  obtain ⟨t, ht⟩ := Good.of_finite _ K rfl (hG.subgroup K)
  obtain ⟨n, hn⟩ := hconj s t (by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hs,
      orderOf_eq_card_of_forall_mem_zpowers ht, hcard])
  obtain ⟨g, hg⟩ := isConj_iff.1 hn
  refine ⟨g, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hs ⟨x, hx⟩
    have hx' : (s : T) ^ i = x := congrArg Subtype.val hi
    change g * x * g⁻¹ ∈ K
    rw [← hx', ← conj_zpow, hg]
    exact zpow_mem (pow_mem t.2 n) i
  · rw [← hcard, Subgroup.card_map_of_injective (MulAut.conj g).injective]
