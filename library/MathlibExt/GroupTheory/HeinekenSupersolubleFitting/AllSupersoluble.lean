/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SplitAction
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftSeries

/-!
# Supersolubility from the elementary action on the normal eleven-subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
private instance instFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem prime_normal {G : Type} [Group G] [Finite G] [Nontrivial G] (h : SplitAction G) :
    ∃ (p : ℕ) (K : Subgroup G), p.Prime ∧ K.Normal ∧ Nat.card K = p := by
  obtain ⟨S, C, hS, hp, hq, hc, hr, he⟩ := h
  by_cases ht : S = ⊥
  · have hi := (MonoidHom.ker_eq_bot_iff (QuotientGroup.mk' S)).mp
      ((QuotientGroup.ker_mk' S).trans ht)
    have hG := hq.of_injective _ hi
    have hpT := hG.of_injective (⊤ : Subgroup G).subtype (⊤ : Subgroup G).subtype_injective
    have hne := primeCenter_ne_bot (⊤ : Subgroup G) hpT
    obtain ⟨g, hg, hg1⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
    have hcent : zpowers g ≤ center G := zpowers_le.mpr
      (mem_center_iff.mpr (fun a => mem_centralizer_iff.mp hg.1.2 a (mem_top a)))
    exact ⟨5, zpowers g, by decide, normal_of_le_center hcent, (Nat.card_zpowers g).trans
      (orderOf_eq_prime hg.2 (fun h => hg1 (mem_bot.mpr h)))⟩
  · have instNTS := (nontrivial_iff_ne_bot S).mpr ht
    obtain ⟨K, hn, hcard⟩ := normal_eleven S C hp hc hr he
    exact ⟨11, K, by decide, hn, hcard⟩

/-- A finite group satisfying the split-action conditions has a normal series with cyclic factors.
-/
theorem series_of_splitAction {G : Type} [Group G] [Finite G] (h : SplitAction G) : Series G := by
  generalize hcard : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    by_cases htriv : Nat.card G = 1
    · have instSub := (Nat.card_eq_one_iff_unique.mp htriv).1
      exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _,
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · have instNtg : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
        have hpos : 0 < Nat.card G := Nat.card_pos; omega)
      obtain ⟨p, K, hp, hn, hc⟩ := prime_normal h
      have instPrime : Fact p.Prime := ⟨hp⟩
      have instCyc : IsCyclic K := isCyclic_of_prime_card hc
      have hlt : Nat.card (G ⧸ K) < Nat.card G := by
        rw [← K.card_mul_index, ← K.index_eq_card, hc]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt K.index_pos
      exact lift_series K (ih _ hlt (splitAction_image (QuotientGroup.mk' K)
        (QuotientGroup.mk'_surjective K) h) rfl)

/-- Every key group has a normal series with cyclic factors. -/
theorem member_series {T : Type} [Group T] (h : Member T) : Series T := by
  have instFiniteT := h.finite
  exact series_of_splitAction (member_splitAction h)

end HeinekenWitness.Key
