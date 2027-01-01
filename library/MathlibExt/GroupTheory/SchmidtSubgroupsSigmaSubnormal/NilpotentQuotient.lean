/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.CoprimeAction
import Mathlib.GroupTheory.IsPerfect

/-!
# Nilpotence modulo the block cores

A minimal nontrivial normal subgroup of an image is either perfect or abelian.
The former would supply a forbidden coprime action. In the latter case a normal
prime-power subgroup gives the induction step for normality of the Sylow subgroups.
-/

open Subgroup
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal

variable {G H I : Type} [Group G] [Finite G] [Group H] {σ : I → Set ℕ}
  (hσ : IsPrimePartition σ)
  (hG : ∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S)
  {f : G →* H} (hf : Function.Surjective f) (hker : (⨆ j, piCore (σ j) G) ≤ f.ker)

include hσ hG hf hker

private theorem exists_normal_prime_group [Finite H] [Nontrivial H] :
    ∃ p : ℕ, p.Prime ∧ ∃ A : Subgroup H, A.Normal ∧ A ≠ ⊥ ∧ IsPGroup p A := by
  obtain ⟨J, h⟩ := exists_minimal_of_wellFoundedLT (fun J : Subgroup H => J.Normal ∧ J ≠ ⊥)
    ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨hn, hj⟩ := h.prop
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt J.eq_bot_of_card_eq hj)
  have : Fact p.Prime := ⟨hp⟩
  have hab : IsMulCommutative J := by
    apply commutator_self_eq_bot_iff.mp
    by_contra hne
    have he : ⁅J, J⁆ = J := le_antisymm (commutator_le_left J J)
      (h.2 ⟨inferInstance, hne⟩ (commutator_le_left J J))
    have : Group.IsPerfect J := Subgroup.isPerfect_iff.mpr he
    obtain ⟨q, hq, hqp, B, x, hb, ⟨k, hk⟩, hnorm, hc, z, hz, hm⟩ :=
      exists_prime_action_of_perfect (G := J) Group.IsPerfect.commutator_eq_top hd
    have : Fact q.Prime := ⟨hq⟩
    apply hm
    apply J.subtype_injective
    refine commute_of_kills_block_cores hσ hG hf hker hqp.symm (hb.map J.subtype)
      (x := J.subtype x) ⟨k, congrArg J.subtype hk⟩ ?_ ?_ _ ⟨z, hz, rfl⟩
    · rintro _ ⟨b, hB, rfl⟩
      exact ⟨_, hnorm b hB, rfl⟩
    · rintro _ ⟨b, hB, rfl⟩
      exact (hc b hB).map J.subtype
  obtain ⟨P⟩ : Nonempty (Sylow p J) := inferInstance
  have : (P : Subgroup J).Characteristic := P.characteristic_of_normal inferInstance
  exact ⟨p, hp, P.map J.subtype, inferInstance, fun he => P.ne_bot_of_dvd_card hd
    ((map_eq_bot_iff_of_injective _ J.subtype_injective).mp he), P.isPGroup.map J.subtype⟩

private theorem centralizes_normal_prime_group {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {A : Subgroup H} [hn : A.Normal] (ha : IsPGroup p A)
    (x : H) (k : ℕ) (hk : x ^ q ^ k = 1) : ∀ a ∈ A, Commute x a := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at hk
    subst x
    exact fun _ _ => Commute.one_left _
  | succ k ih =>
    rw [pow_succ', pow_mul] at hk
    exact commute_of_kills_block_cores hσ hG hf hker hpq ha
      ⟨k + 1, by rw [pow_succ', pow_mul]; exact hk⟩
      (fun z hz => hn.conj_mem z hz x) (ih (x ^ q) hk)

/-- Let `σ` partition the primes. If every Schmidt subgroup of a finite group is
`σ`-subnormal, each surjective image that kills every block core is nilpotent. -/
public theorem nilpotent_of_kills_block_cores [Finite H] : Group.IsNilpotent H := by
  induction he : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    rcases subsingleton_or_nontrivial H with h | h
    · exact inferInstance
    obtain ⟨p, hp, A, hn, hA, ha⟩ := exists_normal_prime_group hσ hG hf hker
    have : Fact p.Prime := ⟨hp⟩
    have hlt : Nat.card (H ⧸ A) < n := by
      rw [← he, ← A.index_eq_card, ← A.index_mul_card]
      exact lt_mul_of_one_lt_right A.index_pos (A.one_lt_card_iff_ne_bot.mpr hA)
    have hs := QuotientGroup.mk'_surjective A
    have hnil := ih _ hlt (f := (QuotientGroup.mk' A).comp f) (hs.comp hf)
      (fun x hx => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        MonoidHom.mem_ker.mp (hker hx), map_one]) rfl
    have hnormal := ((Group.isNilpotent_of_finite_tfae (G := H ⧸ A)).out 1 4).mp hnil
    apply ((Group.isNilpotent_of_finite_tfae (G := H)).out 1 4).mpr
    intro q hq U
    have hU : ((U : Subgroup H) ⊔ A).Normal := by
      rw [← QuotientGroup.ker_mk' A, ← comap_map_eq]
      exact Normal.comap (hnormal q hq (U.mapSurjective hs)) _
    have hle : A ≤ normalizer (U : Set H) := by
      by_cases hpq : p = q
      · subst q
        exact (ha.le_sylow_of_normal U).trans le_normalizer
      refine le_trans (b := centralizer (U : Set H)) ?_ (centralizer_le_normalizer _)
      intro a ha'
      refine mem_centralizer_iff.mpr fun x hx => ?_
      obtain ⟨k, hk⟩ := U.isPGroup ⟨x, hx⟩
      exact centralizes_normal_prime_group hσ hG hf hker hpq ha x k
        (congrArg U.1.subtype hk) a ha'
    apply normalizer_eq_top_iff.mp
    exact (sup_eq_left.mpr (sup_le le_normalizer hle)).symm.trans
      (U.normalizer_sup_eq_top' (N := (U : Subgroup H) ⊔ A) le_sup_left)

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
