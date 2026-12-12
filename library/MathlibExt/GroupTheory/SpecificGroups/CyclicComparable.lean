/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Finite groups whose cyclic subgroups are comparable

A nontrivial finite group in which, for any two distinct elements, one is a power of the other
is cyclic of prime-power order.

## Main results

* `isCyclic_and_isPrimePow_card_of_mem_zpowers_or`
-/

@[expose] public section

/-- If in a nontrivial finite group every two distinct elements satisfy `x ∈ zpowers y` or
`y ∈ zpowers x`, then the group is cyclic and its order is a prime power. -/
theorem isCyclic_and_isPrimePow_card_of_mem_zpowers_or {G : Type*} [Group G] [Fintype G]
    [Nontrivial G]
    (h : ∀ x y : G, x ≠ y → (x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x)) :
    IsCyclic G ∧ IsPrimePow (Fintype.card G) := by
  have hcyclic : IsCyclic G := by
    obtain ⟨g, _, hg⟩ :=
      Finset.exists_max_image (Finset.univ : Finset G) (orderOf ·) Finset.univ_nonempty
    simp only [Finset.mem_univ, true_implies] at hg
    have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := by
      intro x
      by_contra hx
      have hne : x ≠ g := fun heq => hx (heq ▸ Subgroup.mem_zpowers g)
      cases h x g hne with
      | inl hxg => exact hx hxg
      | inr hgx =>
        have hle : orderOf g ≤ orderOf x :=
          Nat.le_of_dvd (orderOf_pos x) (orderOf_dvd_of_mem_zpowers hgx)
        have heq : orderOf g = orderOf x := le_antisymm hle (hg x)
        have hsub : Subgroup.zpowers g ≤ Subgroup.zpowers x :=
          Subgroup.zpowers_le_of_mem hgx
        have hcard : Nat.card (Subgroup.zpowers x) ≤ Nat.card (Subgroup.zpowers g) := by
          simp [Nat.card_eq_fintype_card, Fintype.card_zpowers, heq]
        have heqsub := Subgroup.eq_of_le_of_card_ge hsub hcard
        exact hx (heqsub ▸ Subgroup.mem_zpowers x)
    exact ⟨⟨g, fun x => hgen x⟩⟩
  constructor
  · exact hcyclic
  · -- G is cyclic and nontrivial, show card G is a prime power
    have hcard_gt_one : 1 < Fintype.card G := Fintype.one_lt_card
    rw [isPrimePow_iff_card_primeFactors_eq_one]
    by_contra hne1
    have hnonempty : (Fintype.card G).primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := Nat.primeFactors_eq_empty.mp hempty
      omega
    have hge2 : 1 < (Fintype.card G).primeFactors.card := by
      rcases hnonempty with ⟨x, hx⟩
      have hcard_ge1 : 1 ≤ (Fintype.card G).primeFactors.card :=
        Finset.card_pos.mpr ⟨x, hx⟩
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hge2
    rw [Nat.mem_primeFactors] at hp hq
    obtain ⟨hpp, hpdvd, _⟩ := hp
    obtain ⟨hqp, hqdvd, _⟩ := hq
    have hp_fact : Fact (Nat.Prime p) := ⟨hpp⟩
    have hq_fact : Fact (Nat.Prime q) := ⟨hqp⟩
    obtain ⟨a, ha⟩ := @exists_prime_orderOf_dvd_card G _ _ p hp_fact hpdvd
    obtain ⟨b, hb⟩ := @exists_prime_orderOf_dvd_card G _ _ q hq_fact hqdvd
    have hab : a ≠ b := by
      intro heq
      rw [heq] at ha
      rw [ha] at hb
      exact hpq hb
    cases h a b hab with
    | inl hab' =>
      have hdvd : orderOf a ∣ orderOf b := orderOf_dvd_of_mem_zpowers hab'
      rw [ha, hb] at hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hdvd)
    | inr hba' =>
      have hdvd : orderOf b ∣ orderOf a := orderOf_dvd_of_mem_zpowers hba'
      rw [ha, hb] at hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hdvd).symm
