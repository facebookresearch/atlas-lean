/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.SmallestPrime
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# Solvability from the commutator power condition

In a nontrivial finite group satisfying `PairPowers`, the elements of
order prime to the smallest prime divisor of the group order form a
proper normal subgroup. If this subgroup is trivial then the group
has prime power order. Otherwise induction applies to both the
subgroup and the quotient.
-/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G : Type*} [hG : Group G]

private theorem subgroup_powers (h : PairPowers G) (H : Subgroup G) : PairPowers H := by
  intro x y z hz
  obtain ⟨n, hn⟩ := h x y z (hz.imp (congrArg Subtype.val) (congrArg Subtype.val))
  exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
    commutatorElement_def] using hn)⟩

/-- The commutator power condition descends to the quotient by any
normal subgroup. -/
public theorem PairPowers.quotient (h : PairPowers G) (N : Subgroup G) [N.Normal] :
    PairPowers (G ⧸ N) := by
  intro x y z hz
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
  rcases hz with rfl | rfl
  · obtain ⟨n, hn⟩ := h a b a (.inl rfl)
    exact ⟨n, by simpa only [map_mul, map_inv, map_commutatorElement, map_pow]
      using congrArg (QuotientGroup.mk' N) hn⟩
  · obtain ⟨n, hn⟩ := h a b a⁻¹ (.inr rfl)
    exact ⟨n, by simpa only [map_mul, map_inv, map_commutatorElement, map_pow]
      using congrArg (QuotientGroup.mk' N) hn⟩

/-- A finite group satisfying the commutator power condition is solvable. -/
public theorem PairPowers.solvable [Finite G] (h : PairPowers G) :
    Group.IsSolvable G := by
  induction G using Finite.induction_subsingleton_or_nontrivial generalizing hG with
  | hbase => infer_instance
  | hstep G ih =>
    let p := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime (by
      intro he; exact not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp he).1
        inferInstance)
    have : Fact p.Prime := ⟨hp⟩
    let N : Subgroup G :=
      { carrier := {x | p.Coprime (orderOf x)}
        one_mem' := by simp
        inv_mem' := fun {x} hx ↦ show p.Coprime (orderOf x⁻¹) by rwa [orderOf_inv]
        mul_mem' := fun hx hy ↦ coprime_mul h rfl hx hy }
    have : N.Normal := by
      constructor
      intro x hx g
      change p.Coprime (orderOf (MulAut.conj g x))
      rwa [MulEquiv.orderOf_eq]
    have ht : N ≠ ⊤ := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (Nat.minFac_dvd _)
      intro he
      have hm : p.Coprime (orderOf x) := show x ∈ N by rw [he]; trivial
      rw [hx] at hm
      exact hp.ne_one (hm.eq_one_of_dvd (dvd_refl _))
    by_cases hb : N = ⊥
    · have hpow : IsPGroup p G := by
        refine IsPGroup.iff_card.mpr ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
          Nat.card_pos.ne' ?_⟩
        intro q hq hqd
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqd
        by_contra e
        have hm : x ∈ N := show p.Coprime (orderOf x) by
          rw [hx]; exact (Nat.coprime_primes hp hq).mpr (Ne.symm e)
        rw [hb, Subgroup.mem_bot] at hm
        exact hq.ne_one (hx.symm.trans (hm ▸ orderOf_one))
      have := hpow.isNilpotent
      infer_instance
    · have hN : Nat.card N < Nat.card G := by
        simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
      have hQ : Nat.card (G ⧸ N) < Nat.card G := by
        rw [N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos ((N.one_lt_card_iff_ne_bot).mpr hb)
      exact (Group.isSolvable_iff_subgroup_quotient N).mpr
        ⟨ih _ hN (subgroup_powers h N), ih _ hQ (h.quotient N)⟩

end MathlibExt.GroupTheory.CyclicPairDerived
