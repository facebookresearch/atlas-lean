/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index

/-! # Normal subgroups of finite p-groups -/

namespace Subgroup

/-- If a group $G$ has order $p^n$ for a prime $p$ and a nonnegative integer $n$, then for
every integer $0 \le m \le n$ it has a normal subgroup of order $p^m$.

Source: [J. S. Milne, *Group Theory* (Corollary 4.17, p. 63)][milne2025gt] (not read; unverified).
-/
public theorem exists_normal_card_eq_pow_of_card_eq_pow {G : Type*} [Group G] {p n m : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (hmn : m ≤ n) :
    ∃ H : Subgroup G, Nat.card H = p ^ m ∧ H.Normal := by
  induction m generalizing G n with
  | zero => exact ⟨⊥, by simp, normal_bot⟩
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hmn).elim
    | succ n =>
      have : Fact p.Prime := ⟨hp⟩
      have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ pow_ne_zero _ hp.ne_zero)
      have hPG := IsPGroup.of_card hG
      have : Nontrivial G := hPG.nontrivial_iff_card.mpr ⟨n + 1, Nat.succ_pos n, hG⟩
      have : Nontrivial (center G) := hPG.center_nontrivial
      have hdvd : p ∣ Nat.card (center G) :=
        (hPG.to_subgroup (center G)).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
      let N := zpowers (z : G)
      have hN : Nat.card N = p := by
        change Nat.card (zpowers (z : G)) = p
        rw [Nat.card_zpowers]
        exact (orderOf_injective (center G).subtype Subtype.coe_injective z).trans hz
      have : N.Normal := normal_of_le_center (zpowers_le.mpr z.property)
      let : Group (G ⧸ N) := QuotientGroup.Quotient.group N
      have hq : Nat.card (G ⧸ N) = p ^ n := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        simpa only [hN, hG, pow_succ] using N.card_eq_card_quotient_mul_card_subgroup.symm
      obtain ⟨K, hK, hKn⟩ := ih hq (Nat.le_of_succ_le_succ hmn)
      let H := (QuotientGroup.comapMk'OrderIso N K).val
      have hi : H.index = K.index :=
        K.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      refine ⟨H, Nat.eq_of_mul_eq_mul_left K.index_pos ?_, ?_⟩
      · calc
          K.index * Nat.card H = Nat.card G := by rw [← hi, H.index_mul_card]
          _ = Nat.card (G ⧸ N) * p := by rw [← hN, ← N.card_eq_card_quotient_mul_card_subgroup]
          _ = K.index * p ^ (m + 1) := by rw [← K.index_mul_card, hK, pow_succ, mul_assoc]
      · change (K.comap (QuotientGroup.mk' N)).Normal
        rw [← QuotientGroup.ker_mk' K, MonoidHom.comap_ker]
        exact MonoidHom.normal_ker ((QuotientGroup.mk' K).comp (QuotientGroup.mk' N))

end Subgroup
