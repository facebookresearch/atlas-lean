/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionEightSection
public import MathlibExt.GroupTheory.GlaubermanZStar.CyclicSection
public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalComparison
import MathlibExt.GroupTheory.GlaubermanZStar.LocalCharacterRestriction

/-!
# The order-four column of the quaternion principal block

Induction preserves the norm-four section. On its support principal characters are
constant on the odd kernel cosets by Brauer comparison. Their values at a rotation
are therefore actual coefficients of a single virtual character of squared norm four.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup BurnsidePaqb IsLocalRing NumberField

private theorem positive_fibre {G : Type} [Group G] [Fintype G] (s : G) (hs : orderOf s = 4)
    (H : Subgroup G) (hCH : centralizer ({s} : Set G) ≤ H) (sH : H) (hsH : sH.val = s)
    (q : H →* QuaternionGroup 2) (hk : Odd (Nat.card q.ker))
    (hkc : ∀ z ∈ q.ker, z.val ∈ centralizer ({s} : Set G))
    (p : Ideal (𝓞 (CyclotomicField (Nat.card G) ℚ))) [p.IsPrime]
    [p.LiesOver (Ideal.span {(2 : ℤ)})] (φ : Localization.AtPrime p →+* ℂ)
    (i : Irr G) (hi : i ∈ principalBlock G φ) (y : H) (hy : q y = q sH) :
    Irr.charFun G i y.val = Irr.charFun G i s := by
  let C := centralizer ({s} : Set G)
  let j := inclusion hCH
  let L := q.ker.comap j
  have hL : L.Normal := inferInstanceAs (q.ker.comap j).Normal
  let l : L →* q.ker := (j.comp L.subtype).codRestrict q.ker (fun z ↦ z.property)
  have hl : Function.Injective l := fun a b h ↦ Subtype.ext <| inclusion_injective hCH
    (congrArg Subtype.val h)
  have ho := hk.of_dvd_nat (card_dvd_of_injective l hl)
  let z := sH⁻¹ * y
  have hz : z ∈ q.ker := by change q (sH⁻¹ * y) = 1; rw [map_mul, map_inv, hy, inv_mul_cancel]
  let w : C := ⟨z.val, hkc z hz⟩
  have hw : w ∈ L := hz
  have hchar := residue_char_two p
  have he := restriction_of_brauer_comparison φ s (hs ▸ pow_orderOf_eq_one s) L ho ⟨w, hw⟩ i hi
    (principal_comparison_at_two_element G p s 2 hs)
  have hprod : s * w.val = y.val := by
    rw [← hsH]
    exact congrArg H.subtype (mul_inv_cancel_left sH y)
  change Irr.charFun G i (s * w.val) = _ at he
  rwa [hprod] at he

/-- **Order-four principal column from the normalizer.** Suppose $s$ has order four,
$H=N_G(\langle s\rangle)$ maps onto $Q_8$ taking $s$ to a rotation generator, and the
kernel has odd order and centralizes $s$. For cyclotomic local coefficients at two, there
is a vector of integers of squared norm four with trivial entry one whose entries on the
principal block are exactly the ordinary character values at $s$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, (14.16)–(14.20); §13, Theorems 13.11 and 13.27)][dade1971blocknotes]. -/
public theorem quaternion_order_four_column {G : Type} [Group G] [Fintype G] (s : G)
    (hs : orderOf s = 4) (H : Subgroup G) (hH : H = normalizer (zpowers s : Set G))
    (sH : H) (hsH : sH.val = s) (q : H →* QuaternionGroup 2) (hq : Function.Surjective q)
    (hqs : q sH = a 1) (hk : Odd (Nat.card q.ker))
    (hkc : ∀ z ∈ q.ker, z.val ∈ centralizer ({s} : Set G))
    (p : Ideal (𝓞 (CyclotomicField (Nat.card G) ℚ))) [p.IsPrime]
    [p.LiesOver (Ideal.span {(2 : ℤ)})] (φ : Localization.AtPrime p →+* ℂ) :
    ∃ b : Irr G → ℤ, b (Irr.triv G) = 1 ∧ ∑ i, (b i) ^ 2 = 4 ∧
      ∀ i ∈ principalBlock G φ, Irr.charFun G i s = b i := by
  classical
  let instH : Fintype H := Fintype.ofFinite H
  have hCH : centralizer ({s} : Set G) ≤ H := by
    rw [hH, ← centralizer_closure, ← zpowers_eq_closure]
    exact centralizer_le_normalizer _
  obtain ⟨f, hf, hc, hinv, hmean, hn, hsupport⟩ := quaternion_eight_section_character q hq
  have hsup (y : H) (hy : f y ≠ 0) : s ∈ zpowers y.val := by
    have hm : q sH ∈ zpowers (q y) := by
      rcases hsupport y hy with h | h <;> rw [hqs, h] <;> simp
    have hso : orderOf sH = 2 ^ 2 := (orderOf_coe sH).symm.trans (hsH ▸ hs)
    have hcz (z : H) (hz : z ∈ q.ker) : Odd (orderOf z) ∧ Commute sH z := by
      refine ⟨(orderOf_coe (⟨z, hz⟩ : q.ker)) ▸ hk.of_dvd_nat (orderOf_dvd_natCard _), ?_⟩
      apply Subtype.ext
      change sH.val * z.val = z.val * sH.val
      rw [hsH]
      exact (mem_centralizer_singleton_iff.mp (hkc z hz)).symm.eq
    obtain ⟨k, h⟩ := mem_zpowers_iff.mp (lift_section_through_kernel q 2 hso hcz hm)
    exact ⟨k, (congrArg H.subtype h).trans hsH⟩
  have hti (x y : H) (hx : f x ≠ 0) (hy : f y ≠ 0) (g : G) (h : g⁻¹ * x.val * g = y.val) :
      g ∈ H := hH.symm ▸ normalizes_of_cyclic_section
        (zpowers_le.mpr (hsup x hx)) (zpowers_le.mpr (hsup y hy)) h
  obtain ⟨b, hb⟩ := section_lattice H hf
  obtain ⟨ht, hnorm⟩ := virtual_moments _ b hb
  have ht' := ht.symm.trans ((section_mean H f).trans hmean)
  have hn' := hnorm.symm.trans
    ((section_norm H f hc (fun x hx ↦ (hinv x).trans_ne hx) hti).trans hn)
  refine ⟨b, by exact_mod_cast ht', by exact_mod_cast hn', fun i hi ↦ ?_⟩
  symm
  apply section_coefficient H f b hb hmean
  intro y hy
  let w := y⁻¹
  have hw : f w ≠ 0 := (hinv y).trans_ne hy
  have hpos (z : H) (hz : q z = a 1) := positive_fibre s hs H hCH sH hsH q hk hkc p φ i hi z
    (hz.trans hqs.symm)
  rcases hsupport w hw with h | h
  · exact hpos w h
  · obtain ⟨r, hr⟩ := hq (xa 0)
    have hq' : q (r * w * r⁻¹) = a 1 := by
      rw [q.map_mul, q.map_mul, q.map_inv r, h, hr]
      decide
    change Irr.charFun G i w.val = _
    simpa only [coe_mul, coe_inv, Irr.charFun_classfun] using hpos (r * w * r⁻¹) hq'

end MathlibExt.GroupTheory.GlaubermanZStar
