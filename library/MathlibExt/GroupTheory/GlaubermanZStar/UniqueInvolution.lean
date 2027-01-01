/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionInversion
public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionPresentation

/-!
# The unique-involution classification

The action on a self-centralizing cyclic normal subgroup detects elements of the quotient.
Each quotient involution acts by inversion. Inversion on a cyclic group of order divisible
by four cannot be a square automorphism, so the quotient has order at most two.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuotientGroup

variable {G : Type*} [Group G] [Finite G]

private theorem square_cannot_invert {a : G} (h4 : 4 ∣ orderOf a) (hn : (zpowers a).Normal)
    (b : G) : MulAut.conj (b ^ 2) a ≠ a⁻¹ := by
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hn.conj_mem a (mem_zpowers a) b)
  change a ^ k = MulAut.conj b a at hk
  intro h
  have hk' : a ^ (k * k) = a⁻¹ := by
    rw [sq, map_mul, MulAut.mul_apply, ← hk, map_pow, ← hk, ← pow_mul] at h
    exact h
  have hd := h4.trans (orderOf_dvd_of_pow_eq_one (show a ^ (k * k + 1) = 1 by
    rw [pow_succ, hk', inv_mul_cancel]))
  have hmod := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> simp [h] at hmod

private theorem sq_mem_of_unique_involution (hG : IsPGroup 2 G) {a t : G}
    (hu : ∀ x : G, orderOf x = 2 → x = t) (hn : (zpowers a).Normal)
    (hC : centralizer (zpowers a : Set G) = zpowers a) (htA : t ∈ zpowers a)
    (h4 : 4 ∣ orderOf a) (b : G) : b ^ 2 ∈ zpowers a := by
  let A := zpowers a
  let q := mk' A
  have nofour (v : G ⧸ A) (hv : orderOf v = 4) : False := by
    obtain ⟨w, hw⟩ := mk'_surjective A v
    change q w = v at hw
    have hout : w ^ 2 ∉ A := by
      intro hm
      have hq : q (w ^ 2) = 1 := (eq_one_iff _).mpr hm
      rw [map_pow, hw] at hq
      exact pow_ne_one_of_lt_orderOf (by decide : 2 ≠ 0) (by omega) hq
    have hin : (w ^ 2) ^ 2 ∈ A := by
      apply (eq_one_iff _).mp
      change q ((w ^ 2) ^ 2) = 1
      rw [map_pow, map_pow, hw, ← pow_mul, show 2 * 2 = orderOf v by omega, pow_orderOf_eq_one]
    exact square_cannot_invert h4 hn w (inversion_of_square_mem hG hu hn hC htA hout hin).1
  apply (eq_one_iff _).mp
  change q (b ^ 2) = 1
  rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
  obtain ⟨k, hk⟩ := (hG.to_quotient A).exists_orderOf_eq_pow (q b)
  match k with
  | 0 => simp [hk]
  | 1 => simp [hk]
  | k + 2 =>
    have hd : 4 ∣ orderOf (q b) := by rw [hk, pow_add]; exact dvd_mul_left _ _
    exact (nofour _ (orderOf_pow_orderOf_div (orderOf_pos _).ne' hd)).elim

/-- **Finite two-groups with a unique involution.** Suppose $G$ is a finite $2$-group and
$t\in G$ has order two. If every element of order two equals $t$, then $G$ is cyclic or
is isomorphic to a generalized quaternion group of order $2^{n+3}$ for some $n\ge0$.
In the latter case the rotation subgroup has order $2^{n+2}$ and index two.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.4)][dade1971blocknotes]. -/
public theorem cyclic_or_quaternion_of_unique_involution (hG : IsPGroup 2 G) {t : G}
    (ht : orderOf t = 2) (hu : ∀ x : G, orderOf x = 2 → x = t) :
    IsCyclic G ∨ ∃ n : ℕ, Nonempty (G ≃* QuaternionGroup (2 ^ (n + 1))) := by
  classical
  have hnil := hG.isNilpotent
  obtain ⟨A, hn, hab, hC⟩ := exists_normal_eq_centralizer G
  have hcyc := cyclic_of_unique_involution_of_commutative A (hG.to_subgroup _) fun x y hx hy ↦
    Subtype.ext ((hu _ ((orderOf_coe x).trans hx)).trans (hu _ ((orderOf_coe y).trans hy)).symm)
  obtain ⟨a, rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.mp hcyc
  by_cases htop : zpowers a = ⊤
  · exact Or.inl (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, htop⟩)
  have hdet (x : G) (h : MulAut.conj x a = a) : x ∈ zpowers a := by
    have hax : a ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp h).symm
    rw [← hC]
    exact fun y hy ↦ (mem_centralizer_singleton_iff.mp ((zpowers_le.mpr hax) hy)).eq
  have ha : a ≠ 1 := by
    rintro rfl
    have hmem := hdet t (map_one _)
    have ht1 : t = 1 := by simpa using hmem
    simp [ht1] at ht
  have htA := unique_involution_mem_zpowers hG hu ha
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow a
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have he : orderOf a = 2 := by
      rcases (show m = 0 ∨ m = 1 by omega) with H | H
      · exact (ha (orderOf_eq_one_iff.mp (by simpa [H] using hm))).elim
      · simpa [H] using hm
    apply htop
    apply top_unique
    intro x _
    apply hdet
    exact (hu _ ((orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective a).trans
      he)).trans (hu a he).symm
  obtain ⟨n, hn'⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hord : orderOf a = 2 * 2 ^ (n + 1) := by rw [hm, hn', pow_succ']
  have h4 : 4 ∣ orderOf a := by rw [hm, hn', pow_add]; exact dvd_mul_left _ _
  have hact (x : G) (hx : x ∉ zpowers a) := inversion_of_square_mem hG hu hn hC htA hx
    (sq_mem_of_unique_involution hG hu hn hC htA h4 x)
  obtain ⟨b, hb⟩ := Set.not_subset.mp (show ¬(⊤ : Subgroup G) ≤ zpowers a from
    fun h ↦ htop (top_unique h))
  have hbA := hb.2
  have hcos (x : G) : x ∈ zpowers a ∨ b⁻¹ * x ∈ zpowers a := by
    apply or_iff_not_imp_left.mpr
    intro hx
    apply hdet
    rw [map_mul, map_inv, MulAut.mul_apply, (hact x hx).1, ← (hact b hbA).1]
    exact (MulAut.conj b).symm_apply_apply _
  have hhalf := orderOf_pow_orderOf_div (orderOf_pos a).ne' (hG.dvd_orderOf ha)
  rw [hord, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hhalf
  exact Or.inr ⟨n, equiv_quaternion_of_cosets hord hbA (hact b hbA).1
    ((hact b hbA).2.trans (hu _ hhalf).symm) hcos⟩

end MathlibExt.GroupTheory.GlaubermanZStar
