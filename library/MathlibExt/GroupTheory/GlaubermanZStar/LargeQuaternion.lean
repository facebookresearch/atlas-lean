/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.CyclicSection

/-!
# The ambient normal subgroup for larger generalized quaternion Sylow groups

Inflate the square trace difference from the quaternion complement in the normalizer.
All support points generate cyclic groups containing the same squared rotation, so
induction preserves its norm. The three-term relation yields a proper ordinary kernel.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup BurnsidePaqb

private theorem square_section_kernel {G : Type} [Group G] [Finite G] (s t : G)
    (hs : 4 ∣ orderOf s) (ht : orderOf t = 2)
    (hodd : ∀ x : G, Odd (orderOf (x * t * x⁻¹ * t)))
    (q : normalizer (zpowers s : Set G) →* DihedralGroup 4) (hq : Function.Surjective q)
    (hsupp : ∀ y, squareDifference (q y) ≠ 0 → s ∈ zpowers y.val) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let H := normalizer (zpowers s : Set G)
  let instH : Fintype H := Fintype.ofFinite H
  let f (x : H) := (squareDifference (q x) : ℂ)
  let F := sectionInd H f
  have hsup (x : H) (hx : f x ≠ 0) := hsupp x (fun h ↦ hx (by simp [f, h]))
  obtain ⟨hc, hinv, havg, hmom⟩ := square_difference_data q hq
  have hti (a b : H) (ha : f a ≠ 0) (hb : f b ≠ 0) (x : G) (h : x⁻¹ * a.val * x = b.val) :
      x ∈ H := normalizes_of_cyclic_section (zpowers_le.mpr (hsup a ha))
        (zpowers_le.mpr (hsup b hb)) h
  obtain ⟨a, ha⟩ := section_lattice H (square_difference_virtual q)
  obtain ⟨h1, h2⟩ := virtual_moments F a ha
  have htr : (a (Irr.triv G) : ℂ) = 1 := h1.symm.trans ((section_mean H f).trans havg)
  have hnorm : (∑ i, (a i : ℂ) ^ 2) = 3 := h2.symm.trans
    ((section_norm H f hc (fun x hx ↦ (hinv x).trans_ne hx) hti).trans hmom)
  have hz (g : G) (hg : ¬4 ∣ orderOf g) : F g = 0 := by
    apply section_zero
    intro y hy
    apply not_not.mp
    intro hn
    have he : orderOf y.val = orderOf g := by
      obtain ⟨x, hx⟩ := isConj_iff.mp hy
      rw [← hx]
      exact orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective g
    exact hg (he ▸ hs.trans (orderOf_dvd_of_mem_zpowers (hsup y hn)))
  apply normal_of_norm_three (by simpa only [sq] using (orderOf_eq_prime_iff.mp ht).1) F a ha
  · exact_mod_cast hnorm
  · exact_mod_cast htr
  · exact hz 1 (by simp)
  · exact hz t (by rw [ht]; decide)
  · exact fun x ↦ hz _ (fun hd ↦ (hodd x).not_two_dvd_nat ((by decide : 2 ∣ 4).trans hd))

/-- **Brauer–Suzuki for generalized quaternion Sylow subgroups of order at least sixteen.**
Let a finite group $G$ have a generalized quaternion Sylow $2$-subgroup of order
$2^{m+4}$ with $m\ge0$. Its involution belongs to a proper normal subgroup of $G$.
The subgroup is a kernel of an ordinary nontrivial irreducible constituent of the induced
exceptional trace difference from the normalizer of the squared rotation.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, Theorem 6.8)][dade1971blocknotes]. -/
public theorem brauer_suzuki_large {G : Type} [Group G] [Finite G] (P : Sylow 2 G) (m : ℕ)
    (e : P ≃* QuaternionGroup (2 ^ (m + 2))) (v : P) (hv : orderOf v = 2) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ v.val ∈ N := by
  classical
  let n := 2 ^ (m + 2)
  have hn : 4 ∣ n := by dsimp [n]; rw [pow_add]; exact dvd_mul_left _ _
  let u := P.toSubgroup.subtype.comp e.symm.toMonoidHom
  have hu : Function.Injective u := P.toSubgroup.subtype_injective.comp e.symm.injective
  let s := u (a 2)
  have hs : orderOf s = n := by
    change orderOf (u (a 2)) = n
    rw [orderOf_injective u hu, ← show (a 1 : QuaternionGroup n) ^ 2 = a 2 from a_one_pow 2,
      orderOf_pow_of_dvd (by decide) (by rw [orderOf_a_one]; exact dvd_mul_right 2 n),
      orderOf_a_one, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  let H := normalizer (zpowers s : Set G)
  have hPH : P.toSubgroup ≤ H := by
    intro x hx
    let p : P := ⟨x, hx⟩
    have he : u (e p) = x := congrArg Subtype.val (e.symm_apply_apply p)
    exact he ▸ quaternion_normalizes_rotation u (e p) 2
  let S := P.subtype hPH
  let E : S ≃* QuaternionGroup n := (subgroupOfEquivOfLe hPH).trans e
  let s₀ : S := E.symm (a 2)
  let sH := s₀.val
  have hso : orderOf sH = n := (orderOf_coe sH).symm.trans hs
  obtain ⟨K, hK, hodd, hcen, b, hb⟩ := quaternion_normalizer_odd_complement P e s m hs
  obtain ⟨r, hr, hker⟩ := sylow_retraction S K hodd b hb
  let q := E.toMonoidHom.comp r
  have hq : Function.Surjective q := e.surjective.comp (by
    exact (subgroupOfEquivOfLe hPH).surjective.comp fun x ↦ ⟨x.val, hr x⟩)
  have hqs : q sH = a 2 := by change E (r s₀.val) = _; rw [hr, E.apply_symm_apply]
  have hqc (z : H) (hz : z ∈ q.ker) : Odd (orderOf z) ∧ Commute sH z := by
    have hz' : z ∈ K := hker.le (E.map_eq_one_iff.mp hz)
    exact ⟨(orderOf_coe (⟨z, hz'⟩ : K)) ▸ hodd.of_dvd_nat (orderOf_dvd_natCard (⟨z, hz'⟩ : K)),
      Subtype.ext (hcen hz' s (mem_zpowers s))⟩
  let t := v.val
  have ht : orderOf t = 2 := (orderOf_coe v).trans hv
  have ht2 : t * t = 1 := by simpa only [sq] using (orderOf_eq_prime_iff.mp ht).1
  have hiso (x : G) (h : (x * t * x⁻¹) * t = t * (x * t * x⁻¹)) : x * t * x⁻¹ = t :=
    eq_of_commuting_quaternion_involutions P e
      ((orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective t).trans ht) ht h
  apply square_section_kernel s t (hs.symm ▸ hn) ht
    (fun x ↦ odd_orderOf_mul_of_isolated ht2 hiso (isConj_iff.mpr ⟨x, rfl⟩))
    ((quaternionSquareMap hn).comp q) ((quaternionSquareMap_surjective hn).comp hq)
  intro y hy
  have hm : q sH ∈ zpowers (q y) := hqs.symm ▸ square_difference_support m hn (q y) hy
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (lift_section_through_kernel q (m + 2) hso hqc hm)
  exact ⟨j, congrArg Subtype.val hj⟩

end MathlibExt.GroupTheory.GlaubermanZStar
