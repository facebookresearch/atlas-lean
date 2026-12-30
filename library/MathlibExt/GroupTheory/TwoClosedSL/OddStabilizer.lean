/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.SylowCounts
public import Mathlib.Algebra.Group.Action.Faithful

/-!
# The first orbit of a faithful action

Choose a point moved by the negative identity. The odd order of its stabilizer leaves only
two possible nontrivial cases away from thirteen. If thirteen divides the order, moving the
point within the orbit puts the stabilizer between the upper transvections and their normalizer.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "S" => SL(2, ZMod 13)

private theorem normalizes_seven {H P : Subgroup S} (h : Nat.card H ∣ 168)
    (hp : Nat.card P = 7) (hle : P ≤ H) : H ≤ normalizer (P : Set S) := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hs := sylow_order_of_sq_not_dvd (G := S) Nat.prime_seven
    (by rw [card_sl]; decide) (by rw [card_sl]; decide)
  let Q := (Sylow.ofCard P (hp.trans hs.symm)).subtype hle
  let N := normalizer (Q : Set H)
  have hq : Nat.card Q = 7 := (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hp
  have hn : 7 ∣ Nat.card N := (dvd_of_eq hq.symm).trans (card_dvd_of_le le_normalizer)
  have hm : N.index ≡ 1 [MOD 7] := by
    rw [show N.index = Nat.card (Sylow 7 H) from Q.card_eq_index_normalizer.symm]
    exact card_sylow_modEq_one 7 H
  have hi : N.index ∣ 24 := by
    apply (Nat.dvd_div_iff_mul_dvd (by decide : 7 ∣ 168)).mpr
    rw [mul_comm]
    exact (Nat.mul_dvd_mul_left N.index hn).trans (N.index_mul_card.symm ▸ h)
  have hi' : N.index = 1 ∨ N.index = 8 := by
    have small : ∀ i : Fin 25, i.val ∣ 24 → i.val ≡ 1 [MOD 7] → i.val = 1 ∨ i.val = 8 := by
      decide
    exact small ⟨N.index, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hi)⟩ hi hm
  rcases hi' with h1 | h8
  · have : Subsingleton (Sylow 7 H) := (Nat.card_eq_one_iff_unique.mp
      (Q.card_eq_index_normalizer.trans h1)).1
    exact (normal_subgroupOf_iff_le_normalizer hle).mp Q.normal_of_subsingleton
  · have ht := N.index_mul_card
    rw [h8] at ht
    have h2 : 2 ∣ Nat.card H := by omega
    let z : H := ⟨-1, neg_one_mem_of_two_dvd h2⟩
    have hz : z ∈ center H := mem_center_iff.mpr fun x =>
      Subtype.ext (mem_center_iff.mp neg_one_mem_center x.val)
    have ho : orderOf z = 2 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (show (-1 : S) ^ 2 = 1 by simp [sq]) neg_one_ne
    have hd : 2 ∣ Nat.card N := (dvd_of_eq ho.symm).trans
      (N.orderOf_dvd_natCard (center_le_normalizer _ hz))
    have hx : 16 ∣ 168 := (Nat.mul_dvd_mul_left 8 hd).trans (ht.symm ▸ h)
    exact ((show ¬16 ∣ 168 by decide) hx).elim

/-- A subgroup of `SL(2, ZMod 13)` with order prime to thirteen has order dividing `24` or
`28`. -/
public theorem small_order {H : Subgroup S} (h13 : ¬13 ∣ Nat.card H) :
    Nat.card H ∣ 24 ∨ Nat.card H ∣ 28 := by
  have hcop := ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr h13).symm
  have h : Nat.card H ∣ 168 := hcop.dvd_of_dvd_mul_left (by
    rw [show 13 * 168 = 2184 by decide, ← card_sl]
    exact H.card_subgroup_dvd_card)
  by_cases h7 : 7 ∣ Nat.card H
  · obtain ⟨P, hp, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_seven (n := 1)
      H (by simpa using h7)
    rw [pow_one] at hp
    right
    rw [← (seven_normalizer hp).2]
    exact card_dvd_of_le (normalizes_seven h hp hle)
  · left
    exact (Nat.prime_seven.coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_left h

/-- Every faithful action of `SL(2, ZMod 13)` has a point whose stabilizer has order one,
three, or seven, or contains the upper transvections and has order thirteen or thirty-nine. -/
public theorem exists_first_point {Ω : Type*} [MulAction S Ω] (hf : FaithfulSMul S Ω) :
    ∃ x : Ω, Nat.card (stabilizer S x) = 1 ∨ Nat.card (stabilizer S x) = 3 ∨
      Nat.card (stabilizer S x) = 7 ∨ (upper ≤ stabilizer S x ∧
        (Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39)) := by
  obtain ⟨x, hx⟩ : ∃ x : Ω, (-1 : S) • x ≠ x := by
    by_contra! h
    exact neg_one_ne (FaithfulSMul.eq_of_smul_eq_smul fun x : Ω => (h x).trans (one_smul S x).symm)
  have ho : ¬2 ∣ Nat.card (stabilizer S x) :=
    fun h => hx (mem_stabilizer_iff.mp (neg_one_mem_of_two_dvd h))
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
  by_cases h13 : 13 ∣ Nat.card (stabilizer S x)
  · obtain ⟨g, hg⟩ := exists_upper_le_conjugate h13
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    refine ⟨g • x, .inr (.inr (.inr ⟨hg, ?_⟩))⟩
    rw [← Nat.card_congr (stabilizerEquivStabilizer (g := g) (a := x) rfl).toEquiv]
    have ht : stabilizer S x ≠ ⊤ := fun e => ho (by rw [e, card_top, card_sl]; decide)
    have hd : Nat.card (stabilizer S x) ∣ 39 :=
      hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left (card_dvd_borel ht h13))
    obtain ⟨k, hk⟩ := h13
    rw [hk] at hd
    have hk' : k ∣ 3 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 13)).mp hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hk' with h | h <;> omega
  · refine ⟨x, ?_⟩
    rcases small_order h13 with h | h
    · have hd : Nat.card (stabilizer S x) ∣ 3 :=
        hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left h))
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).imp_right Or.inl
    · have hd : Nat.card (stabilizer S x) ∣ 7 :=
        hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left h)
      exact ((Nat.dvd_prime Nat.prime_seven).mp hd).imp_right (Or.inr ∘ Or.inl)

end MathlibExt.GroupTheory.TwoClosedSL
