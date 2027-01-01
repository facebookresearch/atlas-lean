/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionColumn
public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionEightFusion
import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionKernel

/-!
# The ambient normal subgroup for quaternion Sylow subgroups of order eight

Use transfer unless all six elements of order four fuse. Under full fusion their common
principal column is controlled by the norm-four character from the rotation normalizer.
Orthogonality and the quaternion multiplicities then give a nontrivial kernel.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup BurnsidePaqb IsLocalRing NumberField

/-- **Order-four column bound for a quaternion Sylow subgroup of order eight.** Suppose
$P\simeq Q_8$ is a Sylow subgroup of $G$ and $s$ corresponds to its rotation generator.
The ordinary principal-block values at $s$ are entries of an integral vector of squared
norm four whose trivial entry is one.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, Lemma 14.15 and (14.16)–(14.20))][dade1971blocknotes]. -/
public theorem quaternion_eight_column {G : Type} [Group G] [Fintype G] (P : Sylow 2 G)
    (e : P ≃* QuaternionGroup 2) (p : Ideal (𝓞 (CyclotomicField (Nat.card G) ℚ))) [p.IsPrime]
    [p.LiesOver (Ideal.span {(2 : ℤ)})] (φ : Localization.AtPrime p →+* ℂ) :
    ∃ b : Irr G → ℤ, b (Irr.triv G) = 1 ∧ ∑ i, (b i) ^ 2 = 4 ∧
      ∀ i ∈ principalBlock G φ, Irr.charFun G i (e.symm (a 1)).val = b i := by
  let u := P.toSubgroup.subtype.comp e.symm.toMonoidHom
  let s := u (a 1)
  have hu : Function.Injective u := P.toSubgroup.subtype_injective.comp e.symm.injective
  have hs : orderOf s = 4 := (orderOf_injective u hu _).trans orderOf_a_one
  let H := normalizer (zpowers s : Set G)
  have hPH : P.toSubgroup ≤ H := by
    intro x hx
    let z : P := ⟨x, hx⟩
    have he : u (e z) = x := congrArg Subtype.val (e.symm_apply_apply z)
    exact he ▸ quaternion_normalizes_rotation u (e z) 1
  let S := P.subtype hPH
  let E : S ≃* QuaternionGroup 2 := (subgroupOfEquivOfLe hPH).trans e
  let s₀ : S := E.symm (a 1)
  obtain ⟨K, hK, ho, hC, n, hn⟩ := quaternion_normalizer_odd_complement P e s 0 hs
  obtain ⟨r, hr, hker⟩ := sylow_retraction S K ho n hn
  let q := E.toMonoidHom.comp r
  have hq : Function.Surjective q := E.surjective.comp (fun z ↦ ⟨z.val, hr z⟩)
  have hqs : q s₀.val = a 1 := by change E (r s₀.val) = _; rw [hr, E.apply_symm_apply]
  have hK' : q.ker = K := by
    rw [← hker]
    ext z
    exact E.map_eq_one_iff
  apply quaternion_order_four_column s hs H rfl s₀.val rfl q hq hqs (hK' ▸ ho) _ p φ
  intro z hz
  apply mem_centralizer_singleton_iff.mpr
  exact (hC (hK'.le hz) s (mem_zpowers s)).symm

private theorem fused_counts {G : Type} [Group G] (P : Sylow 2 G)
    (e : P ≃* QuaternionGroup 2) (v : P) (hv : orderOf v = 2)
    (hf : ∀ x y : P, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → IsConj x.val y.val) (i : Irr G) :
    ∃ m k : ℕ, Irr.charFun G i 1 - Irr.charFun G i v.val = 4 * m ∧
      Irr.charFun G i 1 + Irr.charFun G i v.val +
        6 * Irr.charFun G i (e.symm (a 1)).val = 8 * k := by
  let u := P.toSubgroup.subtype.comp e.symm.toMonoidHom
  let ρ : Representation ℂ (QuaternionGroup 2) (Irr.repBundle G i).val :=
    (Irr.repBundle G i).val.ρ.comp u
  have hu (x : QuaternionGroup 2) : ρ.character x = Irr.charFun G i (u x) := by
    rw [Irr.charFun_eq_repBundle_char]
    rfl
  have he : e v = a 2 := quaternion_order_two_iff.mp
    ((orderOf_injective e.toMonoidHom e.injective v).trans hv)
  have hv' : u (a 2) = v.val := he ▸ congrArg Subtype.val (e.symm_apply_apply v)
  have ho (x : QuaternionGroup 2) (hx : x ≠ 1) (hz : x ≠ a 2) : e.symm x ^ 2 ≠ 1 := by
    rw [← map_pow]
    intro h
    exact (by decide : ∀ w : QuaternionGroup 2, w ≠ 1 → w ≠ a 2 → w ^ 2 ≠ 1) x hx hz
      (e.symm.map_eq_one_iff.mp h)
  have hf' (x : QuaternionGroup 2) (hx : x ≠ 1) (hz : x ≠ a 2) :
      ρ.character x = Irr.charFun G i (e.symm (a 1)).val := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (hf _ _ (ho x hx hz) (ho (a 1) (by decide) (by decide)))
    rw [hu, ← hg, Irr.charFun_classfun]
    rfl
  simpa only [hu, u.map_one, hv'] using quaternion_restriction_counts ρ _ hf'

/-- **Brauer–Suzuki for a quaternion Sylow subgroup of order eight.** If a Sylow
$2$-subgroup of a finite group $G$ is quaternion of order eight, its involution belongs
to a proper normal subgroup of $G$. Transfer gives such a subgroup unless all six elements
of order four fuse. In that case a principal-block character has full trace at the involution.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, Theorem 14.11)][dade1971blocknotes]. -/
public theorem brauer_suzuki_eight {G : Type} [Group G] [Finite G] (P : Sylow 2 G)
    (e : P ≃* QuaternionGroup 2) (v : P) (hv : orderOf v = 2) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ v.val ∈ N := by
  classical
  rcases quaternion_eight_fusion_or_normal P e v hv with hf | hn
  swap
  · exact hn
  let instG : Fintype G := Fintype.ofFinite G
  let t := v.val
  let s := (e.symm (a 1)).val
  have ht : orderOf t = 2 := (orderOf_coe v).trans hv
  have hs : orderOf s = 4 := (orderOf_coe (e.symm (a 1))).trans
    ((orderOf_injective e.symm.toMonoidHom e.symm.injective _).trans orderOf_a_one)
  have ht2 : t * t = 1 := by simpa only [sq] using (orderOf_eq_prime_iff.mp ht).1
  have hiso (x : G) (h : (x * t * x⁻¹) * t = t * (x * t * x⁻¹)) : x * t * x⁻¹ = t :=
    eq_of_commuting_quaternion_involutions P e
      ((orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective t).trans ht) ht h
  obtain ⟨p, hmax, hover⟩ := exists_prime_above_two (CyclotomicField (Nat.card G) ℚ)
  obtain ⟨φ, _, _⟩ := cyclotomic_principal_kernel G p
  have hchar := residue_char_two p
  have hzero := RingHom.charZero φ
  let B := principalBlock G φ
  obtain ⟨b, hbu, hb, hcol⟩ := quaternion_eight_column P e p φ
  let d (i : Irr G) : ℤ := Module.finrank ℂ (Irr.repBundle G i).val
  have hd (i : Irr G) : (d i : ℂ) = Irr.charFun G i 1 := by rw [Irr.charFun_one]; rfl
  have hdu : d (Irr.triv G) = 1 := by
    exact_mod_cast (hd (Irr.triv G)).trans (Irr.charFun_triv G 1)
  have he : Even (orderOf s) := hs ▸ (by decide : Even 4)
  have hw (F : Irr G → ℂ) : ∑ i ∈ B, (b i : ℂ) * F i = ∑ i ∈ B, Irr.charFun G i s * F i :=
    Finset.sum_congr rfl fun i hi ↦ congrArg (· * F i) (hcol i hi).symm
  apply Exists.elim (quaternion_column_zero_defect B (Irr.triv G) (trivial_mem_principalBlock φ)
    b d (fun i ↦ Irr.charFun G i t) hb hbu hdu (Irr.charFun_triv G _) (fun i ↦
      (hd i).trans_ne (degree_ne_zero i)) ?_ ?_ ?_ ?_)
  · rintro i ⟨_, hi, hval⟩
    exact proper_normal_of_character_at_degree ht2 i hi (hval.trans (hd i))
  · simp_rw [hd]
    rw [hw]
    exact sum_principal_odd_even φ he (by simp)
  · rw [hw]
    apply sum_principal_even_period
    intro n h
    rw [hs, ht] at h
    exact even_iff_two_dvd.mpr (by omega)
  · simp_rw [hd]
    rw [hw]
    simpa only [mul_comm (Irr.charFun G _ s)] using principal_even_moment φ ht2 hiso he
  · intro i hi
    rw [hd, ← hcol i hi]
    exact fused_counts P e v hv hf i

end MathlibExt.GroupTheory.GlaubermanZStar
