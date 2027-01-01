/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.TwoPart
public import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Retraction on hyperelementary groups

For the prime two the cyclic normal subgroup already complements the Sylow subgroup.
For any other prime the Sylow subgroup lies in that cyclic group, so Burnside transfer
provides a normal complement. In either case the resulting retraction fixes one chosen
Sylow subgroup, not its conjugates.
-/

namespace BrauerSuzuki

open Subgroup

variable {G : Type*} [Group G] [Finite G]

private lemma two_complement (S : Sylow 2 G) (C : Subgroup G) [C.Normal]
    (hc : (Nat.card C).Coprime 2) (hq : IsPGroup 2 (G ⧸ C)) :
    (S : Subgroup G).IsComplement' C := by
  obtain ⟨a, ha⟩ := S.isPGroup.exists_card_eq
  obtain ⟨b, hb⟩ := hq.exists_card_eq
  rw [← index_eq_card] at hb
  have hcop : (Nat.card S).Coprime (Nat.card C) := by rw [ha]; exact hc.symm.pow_left a
  have hcop' : C.index.Coprime (S : Subgroup G).index := by
    rw [hb]
    exact ((Nat.prime_two.coprime_iff_not_dvd).mpr S.not_dvd_index).pow_left b
  have he : Nat.card S = C.index := by
    apply Nat.dvd_antisymm
    · apply hcop.dvd_of_dvd_mul_right
      rw [index_mul_card]
      exact card_subgroup_dvd_card _
    · apply hcop'.dvd_of_dvd_mul_right
      rw [card_mul_index]
      exact C.index_dvd_card
  exact isComplement'_of_coprime (by rw [he, index_mul_card]) hcop

private lemma cyclic_complement (S : Sylow 2 G) (hs : IsCyclic S) :
    ∃ K : Subgroup G, K.Normal ∧ (S : Subgroup G).IsComplement' K := by
  by_cases h : 2 ∣ Nat.card G
  · exact ⟨_, inferInstanceAs (MonoidHom.transferSylow S
      (hs.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr h))).ker.Normal,
      (hs.isComplement' ((Nat.minFac_eq_two_iff _).mpr h)).symm⟩
  · have hS : (S : Subgroup G) = ⊥ := by
      rw [eq_bot_iff_card]
      exact S.isPGroup.card_eq_or_dvd.resolve_right (fun hd =>
        h (dvd_trans hd (card_subgroup_dvd_card _)))
    exact ⟨⊤, inferInstance, by rw [hS]; exact isComplement'_bot_top⟩

private lemma normal_complement (S : Sylow 2 G) {q : ℕ} (hq : q.Prime)
    (C : Subgroup G) [C.Normal] [IsCyclic C] (hc : (Nat.card C).Coprime q)
    (hpow : ∀ g : G, ∃ n : ℕ, g ^ q ^ n ∈ C) :
    ∃ K : Subgroup G, K.Normal ∧ (S : Subgroup G).IsComplement' K := by
  have hquot : IsPGroup q (G ⧸ C) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn⟩ := hpow g
    exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hn⟩
  by_cases he : 2 = q
  · subst q
    exact ⟨C, inferInstance, two_complement S C hc hquot⟩
  have hle : (S : Subgroup G) ≤ C := by
    intro g hg
    let s : S := ⟨g, hg⟩
    have hcop := S.isPGroup.orderOf_coprime ((Nat.coprime_primes Nat.prime_two hq).mpr he) s
    obtain ⟨n, hn⟩ := hquot (QuotientGroup.mk g)
    rw [← QuotientGroup.eq_one_iff]
    apply orderOf_eq_one_iff.mp
    refine Nat.eq_one_of_dvd_coprimes (hcop.pow_right n) ?_ (orderOf_dvd_of_pow_eq_one hn)
    rw [← Subgroup.orderOf_coe s]
    exact orderOf_map_dvd (QuotientGroup.mk' C) g
  exact cyclic_complement S (Subgroup.isCyclic_of_le hle)

/-- Let `H` be a subgroup of a finite group, with a cyclic normal subgroup `C` of order
prime to `q` and quotient a `q`-group, for a prime `q`. Every Sylow 2-subgroup of `H`
admits a retraction from `H` with odd kernel. -/
public theorem exists_retraction (H : Subgroup G) (S : Sylow 2 H) (q : ℕ) (hq : q.Prime)
    (C : Subgroup G) (hle : C ≤ H) (hcyc : IsCyclic C) (hc : (Nat.card C).Coprime q)
    (hn : ∀ g ∈ H, ∀ c ∈ C, g * c * g⁻¹ ∈ C) (hpow : ∀ g ∈ H, ∃ n : ℕ, g ^ q ^ n ∈ C) :
    ∃ r : H →* S, (∀ s : S, r s = s) ∧ Odd (Nat.card r.ker) := by
  let U := C.subgroupOf H
  let e : U ≃* C := subgroupOfEquivOfLe hle
  have : IsCyclic U := isCyclic_of_surjective e.symm e.symm.surjective
  have : U.Normal := ⟨fun c h g => hn g g.2 c h⟩
  have hu : (Nat.card U).Coprime q := by rw [Nat.card_congr e.toEquiv]; exact hc
  obtain ⟨K, hK, hcomp⟩ := normal_complement S hq U hu (fun g => hpow g g.2)
  let r := hcomp.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' K)
  refine ⟨r, fun s => hcomp.QuotientMulEquiv.apply_symm_apply s, ?_⟩
  have hker : r.ker = K := by
    ext g
    change hcomp.QuotientMulEquiv (QuotientGroup.mk g) = 1 ↔ g ∈ K
    rw [map_eq_one_iff _ hcomp.QuotientMulEquiv.injective, QuotientGroup.eq_one_iff]
  rw [hker, ← hcomp.symm.index_eq_card, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact S.not_dvd_index

/-- A retraction of a finite group onto a Sylow 2-subgroup sends any element to the
same value as its 2-part, and that value in the ambient group is conjugate to the 2-part. -/
public theorem retraction_conjugate (S : Sylow 2 G) (r : G →* S) (hr : ∀ s : S, r s = s)
    {e : ℕ} (he : TwoExponent G e) (g : G) :
    r g = r (g ^ e) ∧ IsConj (r g : G) (g ^ e) := by
  have he' := he.pull (S : Subgroup G).subtype Subtype.coe_injective
  have hrg : r g = r (g ^ e) := by
    rw [map_pow, he'.fixes _ (S.isPGroup _)]
  refine ⟨hrg, ?_⟩
  obtain ⟨s, hs⟩ := conjugate_element S (g ^ e) (he.power g)
  apply IsConj.trans _ hs.symm
  obtain ⟨a, ha⟩ := isConj_iff.mp hs
  have h := congrArg r ha
  rw [map_mul, map_mul, map_inv, hr, ← hrg] at h
  exact isConj_iff.mpr ⟨(r a : G), congrArg Subtype.val h⟩

end BrauerSuzuki
