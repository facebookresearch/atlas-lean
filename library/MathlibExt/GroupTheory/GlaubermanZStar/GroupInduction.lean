/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.UniqueInvolution
import MathlibExt.GroupTheory.GlaubermanZStar.SmallQuaternion
import MathlibExt.GroupTheory.GlaubermanZStar.LargeQuaternion
import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalComparison
import MathlibExt.GroupTheory.GlaubermanZStar.LocalCharacterRestriction
import MathlibExt.GroupTheory.GlaubermanZStar.NormalReduction
import MathlibExt.GroupTheory.GlaubermanZStar.SecondInvolution
import MathlibExt.GroupTheory.GlaubermanZStar.CyclicSylow

/-!
# Global induction from the quaternion normal subgroup theorem

Integral principal-block comparison supplies the character restriction on involution
centralizers. Centralizer induction and normal generation follow by descending to smaller
groups. A central involution is dealt with by lifting from its quotient.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuotientGroup IsLocalRing NumberField

/-- **Reduction of the isolated-involution theorem to quaternion Sylow subgroups.** Suppose
each involution in a generalized quaternion Sylow $2$-subgroup belongs to a proper normal
subgroup of the ambient finite group. Then for every finite $G$ and $t$ with $t^2=1$ having
no distinct commuting conjugate, there is an odd normal subgroup containing
$gtg^{-1}t^{-1}$ for every $g\in G$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof of Theorem 15.1, using Theorems 6.8, 13.11, 13.27 and 14.11)][dade1971blocknotes]. -/
public theorem isolated_induction_of_quaternion
    (hquat : ∀ (H : Type) [Group H] [Finite H] (P : Sylow 2 H) (n : ℕ),
      Nonempty (P ≃* QuaternionGroup (2 ^ (n + 1))) → ∀ v : P, orderOf v = 2 →
        ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊤ ∧ v.val ∈ N)
    (G : Type) [Group G] [Finite G] (t : G) (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  classical
  by_cases ht1 : t = 1
  · subst t
    exact ⟨⊥, inferInstance, by simp, by simp⟩
  have hto : orderOf t = 2 := orderOf_eq_prime (by simpa only [sq] using ht) ht1
  have hproper (H : Subgroup G) (hne : H ≠ ⊤) (htH : t ∈ H) :
      ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧
        ∀ g : H, g * ⟨t, htH⟩ * g⁻¹ * (⟨t, htH⟩ : H)⁻¹ ∈ N := by
    have hlt : Nat.card H < Nat.card G := by
      simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hne)
    apply isolated_induction_of_quaternion hquat H
    · exact Subtype.ext ht
    · intro g hg
      exact Subtype.ext (hiso g.val (congrArg Subtype.val hg))
  by_cases hgen : ∀ N : Subgroup G, N.Normal → t ∈ N → N = ⊤
  swap
  · push Not at hgen
    obtain ⟨H, hn, htH, hne⟩ := hgen
    obtain ⟨N, hN, ho, hw⟩ := hproper H hne htH
    exact lift_from_normal_overgroup ht hiso H htH N hN ho hw
  by_cases hcentral : ∃ z : G, orderOf z = 2 ∧ z ∈ center G
  · obtain ⟨z, hzo, hzc⟩ := hcentral
    let B := zpowers z
    have hB : B.Normal := normal_of_le_center (zpowers_le.mpr hzc)
    have hcard : Nat.card B = 2 := (Nat.card_zpowers z).trans hzo
    have hp : IsPGroup 2 B := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hcard)
    let q := mk' B
    have hlt : Nat.card (G ⧸ B) < Nat.card G := by
      rw [← B.card_mul_index, ← B.index_eq_card, hcard]
      have hpos := B.index_pos
      omega
    obtain ⟨N, hN, ho, hw⟩ := isolated_induction_of_quaternion hquat
      (G ⧸ B) (q t) (by rw [← map_mul, ht, map_one])
      (isolated_map_of_surjective q (mk'_surjective B) ht hiso)
    exact lift_through_normal_two_subgroup ht hiso B hp N ho fun g ↦ by
      simpa only [map_mul, map_inv] using hw (q g)
  have hpt : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hto,
    pow_one])
  obtain ⟨P, hP⟩ := hpt.exists_le_sylow
  have htP := hP (mem_zpowers t)
  by_cases hs : ∃ s ∈ P, orderOf s = 2 ∧ s ≠ t
  swap
  · have htp : orderOf (⟨t, htP⟩ : P) = 2 := (orderOf_mk ..).trans hto
    have hun (w : P) (hw : orderOf w = 2) : w = ⟨t, htP⟩ := Subtype.ext <|
      not_not.mp fun h ↦ hs ⟨w.val, w.property, (orderOf_coe w).trans hw, h⟩
    rcases cyclic_or_quaternion_of_unique_involution P.isPGroup htp hun with hcy | ⟨n, hq⟩
    · exact exists_odd_normal_of_cyclic_sylow t ht1 ht P hcy
    · obtain ⟨N, hn, hnt, hm⟩ := hquat G P n hq ⟨t, htP⟩ htp
      exact (hnt (hgen N hn hm)).elim
  let instG : Fintype G := Fintype.ofFinite G
  obtain ⟨p, hmax, hover⟩ := exists_prime_above_two (CyclotomicField (Nat.card G) ℚ)
  have hchar := residue_char_two p
  obtain ⟨φ, _, _⟩ := cyclotomic_principal_kernel G p
  have hzero := RingHom.charZero φ
  apply second_involution_of_restriction φ ht hiso hgen P htP hs
  · intro z hz htz
    apply hproper _ _ htz
    intro heq
    apply hcentral ⟨z, hz, ?_⟩
    exact (centralizer_eq_top_iff_subset.mp heq) (Set.mem_singleton z)
  · intro i hi z hz N hn ho y
    have h4 : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hz ▸ (by decide : 2 ∣ 4))
    exact restriction_of_brauer_comparison φ z h4 N ho y i hi
      (principal_comparison_at_two_element G p z 1 (by simpa only [pow_one] using hz))
termination_by Nat.card G

/-- **Odd normal subgroup for an isolated involution.** If $t$ has order two in a finite
$G$ and is the only conjugate of $t$ commuting with $t$, all $gtg^{-1}t^{-1}$ lie in one
normal subgroup of odd order.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Theorem 15.1; §6, Theorem 6.8; §14, Theorem 14.11)][dade1971blocknotes]. -/
public theorem odd_normal_of_isolated_involution (G : Type) [Group G] [Finite G] (t : G)
    (ht : orderOf t = 2)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  apply isolated_induction_of_quaternion _ G t (by simpa only [sq] using
    (orderOf_eq_prime_iff.mp ht).1) hiso
  rintro H instH finH P n ⟨e⟩ v hv
  cases n with
  | zero => exact brauer_suzuki_eight P e v hv
  | succ m => exact brauer_suzuki_large P m e v hv

end MathlibExt.GroupTheory.GlaubermanZStar
