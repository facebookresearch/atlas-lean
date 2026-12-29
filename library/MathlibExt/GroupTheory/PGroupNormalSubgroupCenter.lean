/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Subgroup.Center
import MathlibExt.GroupTheory.BurnsidePaqbReduction

/-! # Normal subgroups and the center of a finite p-group -/

namespace Subgroup

/-- If `p` is prime and `G` has order `p ^ n` with `1 ≤ n`, then each nontrivial normal subgroup
`N` has nontrivial intersection with the center of `G`. -/
public theorem inf_center_ne_bot_of_card_eq_prime_pow {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) (hG : Nat.card G = p ^ n) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : N ⊓ center G ≠ ⊥ := by
  classical
  have hGpos : 1 < Nat.card G := hG ▸ one_lt_pow₀ hp.one_lt (by omega)
  let _ : Finite G := Nat.finite_of_card_ne_zero hGpos.ne_zero
  let _ : Fintype G := Fintype.ofFinite G
  have hNdvd : p ∣ Nat.card N := by
    have hd : Nat.card N ∣ p ^ n :=
      ⟨Nat.card (G ⧸ N), hG.symm.trans ((card_eq_card_quotient_mul_card_subgroup N).trans
        (Nat.mul_comm _ _))⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hN ((eq_bot_iff_card N).mpr (by simpa using hk))
    rw [hk]
    exact dvd_pow_self p hk0
  intro hbot
  let allN := Finset.univ.filter (fun g : G ↦ g ∈ N)
  let nonidentity := allN.erase 1
  have hmem (g : G) : g ∈ nonidentity ↔ g ≠ 1 ∧ g ∈ N := by simp [nonidentity, allN]
  have hcardN : allN.card = Nat.card N := by
    let _ : Fintype N := Fintype.ofFinite N
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_finset' (p := (N : Set G)) allN (by simp [allN])).symm
  have herase : nonidentity.card + 1 = Nat.card N :=
    (Finset.card_erase_add_one (show 1 ∈ allN by simp [allN])).trans hcardN
  have hdiv : p ∣ nonidentity.card := by
    rw [Finset.card_eq_sum_card_image ConjClasses.mk]
    apply Finset.dvd_sum
    intro c hc
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hg1, hgN⟩ := (hmem g).mp hg
    have hfiber : nonidentity.filter (fun x ↦ ConjClasses.mk x = ConjClasses.mk g) =
        BurnsidePaqb.conjClass g := by
      ext x
      rw [Finset.mem_filter, ConjClasses.mk_eq_mk_iff_isConj, BurnsidePaqb.mem_conjClass_iff]
      refine ⟨And.right, fun h ↦ ⟨(hmem x).mpr ⟨?_, ?_⟩, h⟩⟩
      · intro hx
        exact hg1 (isConj_one_left.mp (hx ▸ h.symm))
      · obtain ⟨a, rfl⟩ := isConj_iff.mp h.symm
        exact (inferInstance : N.Normal).conj_mem g hgN a
    rw [hfiber]
    have hclass : (BurnsidePaqb.conjClass g).card ∣ p ^ n :=
      ⟨_, hG.symm.trans (Nat.card_eq_fintype_card.trans
        (BurnsidePaqb.conjClass_card_mul_centralizer_card g).symm)⟩
    have hlarge : ¬ (BurnsidePaqb.conjClass g).card ≤ 1 := by
      intro hone
      have hz : g ∈ center G := mem_center_iff.mpr fun a ↦ by
        apply (mul_inv_eq_iff_eq_mul).mp
        apply Finset.card_le_one_iff.mp hone
        · exact BurnsidePaqb.mem_conjClass_iff.mpr (isConj_iff.mpr ⟨a, rfl⟩).symm
        · exact BurnsidePaqb.mem_conjClass_iff.mpr (IsConj.refl g)
      have hgz : g ∈ N ⊓ center G := ⟨hgN, hz⟩
      exact hg1 (mem_bot.mp (hbot ▸ hgz))
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hclass
    rw [hk] at hlarge ⊢
    exact dvd_pow_self p (fun hk0 ↦ hlarge (by simp [hk0]))
  have h1 := (Nat.dvd_add_iff_right hdiv).mpr (herase.symm ▸ hNdvd)
  exact hp.ne_one (Nat.dvd_one.mp h1)

end Subgroup
