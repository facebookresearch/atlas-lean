/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.SelfCentralizing

/-!
# Conjugation on a self-centralizing cyclic subgroup

For a lift $b$ of a quotient involution and a generator $a$ of the cyclic kernel, the
squares of the elements $a^j b$ are obtained by multiplying $b^2$ by powers of
$a(bab^{-1})$. None can be the identity. This forces the action to be inversion.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup

variable {G : Type*} [Group G]

/-- **The distinguished involution lies in every nontrivial cyclic subgroup.** In a $2$-group
where $t$ is the only possible element of order two, any nonidentity $x$ generates a subgroup
containing $t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof of Lemma 15.4)][dade1971blocknotes]. -/
public theorem unique_involution_mem_zpowers (hG : IsPGroup 2 G) {t : G}
    (hu : ∀ x : G, orderOf x = 2 → x = t) {x : G} (hx : x ≠ 1) : t ∈ zpowers x := by
  have hd := hG.dvd_orderOf hx
  have hp := orderOf_pow_orderOf_div (hG.isOfFinOrder (by decide) x).orderOf_pos.ne' hd
  rw [← hu _ hp]
  exact npow_mem_zpowers ..

private theorem mem_odd_power (hG : IsPGroup 2 G) (a : G) {m : ℕ} (hm : Odd m) :
    a ∈ zpowers (a ^ m) := by
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow a
  rw [mem_zpowers_pow_iff, hk]
  exact (Nat.coprime_two_right.mpr hm).pow_right k

/-- **Inversion by a lift of a quotient involution.** Let $G$ be a finite $2$-group in which
$t$ is the only possible involution. Let $A=\langle a\rangle$ be normal, contain $t$, and
satisfy $C_G(A)=A$. If $b$ lies outside $A$ and $b^2\in A$, then $bab^{-1}=a^{-1}$ and
$b^2=t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.4, elimination following (15.6))][dade1971blocknotes]. -/
public theorem inversion_of_square_mem [Finite G] (hG : IsPGroup 2 G) {t a b : G}
    (hu : ∀ x : G, orderOf x = 2 → x = t) (hn : (zpowers a).Normal)
    (hC : centralizer (zpowers a : Set G) = zpowers a) (htA : t ∈ zpowers a)
    (hb : b ∉ zpowers a) (hbs : b ^ 2 ∈ zpowers a) :
    MulAut.conj b a = a⁻¹ ∧ b ^ 2 = t := by
  let A := zpowers a
  let s := b ^ 2
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hn.conj_mem a (mem_zpowers a) b)
  change a ^ k = MulAut.conj b a at hk
  obtain ⟨l, hl⟩ := mem_powers_iff_mem_zpowers.mpr hbs
  change a ^ l = s at hl
  let d := a ^ (k + 1)
  have hs1 : s ≠ 1 := by
    intro hs
    have hbn : b ≠ 1 := fun h ↦ hb (h ▸ A.one_mem)
    exact hb (hu b (orderOf_eq_prime hs hbn) ▸ htA)
  have hnorm (j : ℤ) : (a ^ j * b) ^ 2 = d ^ j * s := by
    calc
      _ = (a ^ j * MulAut.conj b (a ^ j)) * s := by simp [s, sq, MulAut.conj_apply, mul_assoc]
      _ = _ := by rw [map_zpow, ← hk, ← ((Commute.refl a).pow_right k).mul_zpow, ← pow_succ']
  have hnot : s ∉ zpowers d := by
    rintro ⟨j, hj⟩
    change d ^ j = s at hj
    have hsq : (a ^ (-j) * b) ^ 2 = 1 := by rw [hnorm, zpow_neg, hj, inv_mul_cancel]
    have houtside : a ^ (-j) * b ∉ A := fun h ↦ hb ((A.mul_mem_cancel_left
      (zpow_mem_zpowers a (-j))).mp h)
    exact houtside (hu _ (orderOf_eq_prime hsq (fun he ↦ houtside (he ▸ A.one_mem))) ▸ htA)
  have hle : Even l := by
    apply Nat.not_odd_iff_even.mp
    intro hlo
    have ha := mem_odd_power hG a hlo
    rw [hl] at ha
    have hac : a ∈ centralizer ({b} : Set G) := (zpowers_le.mpr
      (mem_centralizer_singleton_iff.mpr ((Commute.refl b).pow_left 2))) ha
    apply hb
    rw [← hC]
    exact fun x hx ↦ (mem_centralizer_singleton_iff.mp ((zpowers_le.mpr hac) hx)).eq
  have hfour : 4 ∣ k + 1 := by
    by_contra h4
    by_cases ho : Odd (k + 1)
    · exact hnot ((zpowers_le.mpr (mem_odd_power hG a ho)) hbs)
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    have hmo : Odd m := by rw [Nat.odd_iff]; omega
    have hd : a ^ 2 ∈ zpowers d := by
      simpa only [d, show k + 1 = 2 * m by omega, pow_mul] using mem_odd_power hG (a ^ 2) hmo
    obtain ⟨v, hv⟩ := hle
    apply hnot
    rw [← hl, show l = 2 * v by omega, pow_mul]
    exact (zpowers d).pow_mem hd _
  have hfix : s ^ k = s := by
    calc
      s ^ k = (MulAut.conj b) (a ^ l) := by rw [← hl, map_pow, ← hk, pow_right_comm]
      _ = s := by rw [hl]; simp [s, MulAut.conj_apply, sq, mul_assoc]
  obtain ⟨v, hv⟩ : ∃ v, k = 4 * v + 3 := ⟨k / 4, by omega⟩
  have hss : s ^ 2 = 1 := by
    have hpow : (s ^ 2) ^ (2 * v + 1) = 1 := by
      apply mul_right_cancel (b := s)
      rw [one_mul, ← pow_mul, ← pow_succ, show 2 * (2 * v + 1) + 1 = k by omega, hfix]
    have hmem := mem_odd_power hG (s ^ 2) (show Odd (2 * v + 1) from ⟨v, rfl⟩)
    simpa [hpow] using hmem
  have ht := hu s (orderOf_eq_prime hss hs1)
  have hd : d = 1 := by
    by_contra hne
    exact hnot (ht ▸ unique_involution_mem_zpowers hG hu hne)
  refine ⟨?_, ht⟩
  rw [← hk]
  exact eq_inv_of_mul_eq_one_left (show a ^ k * a = 1 by rwa [← pow_succ])

end MathlibExt.GroupTheory.GlaubermanZStar
