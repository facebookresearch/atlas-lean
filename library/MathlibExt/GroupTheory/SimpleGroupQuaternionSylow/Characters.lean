/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Products

/-!
# Ordinary character sums on products of involutions

Convolving twice with a class sum and then taking the regular character detects
which elements can be written as products of two elements of the class.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

private theorem sum_character_mul {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] (t : G) :
    ∃ s : ℂ, ∀ g : G, ∑ x ∈ conjClass t, ρ.character (x * g) = s * ρ.character g := by
  classical
  obtain ⟨s, hs⟩ := exists_scalar_of_central ρ (classSum (conjClass t)) (classSum_central' t)
  have hop : (∑ x ∈ conjClass t, ρ x) = s • (1 : Module.End ℂ V) := by
    have he : ρ.asAlgebraHom (classSum (conjClass t)) = s • 1 := by
      ext v
      simpa only [LinearMap.smul_apply, one_apply_eq_self] using hs v
    simpa only [classSum, map_sum, Representation.asAlgebraHom_of] using he
  refine ⟨s, fun g ↦ ?_⟩
  change ∑ x ∈ conjClass t, LinearMap.trace ℂ V (ρ (x * g)) = _
  simp only [map_mul, ← map_sum, ← Finset.sum_mul, hop, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul, Representation.character]

/-- **Averaging a character over a translated class.** For a finite group $G$, an irreducible
ordinary character $\chi$ and $s,g\in G$, the sum of $\chi(xg)$ over the conjugacy class $C$ of
$s$ is $|C|\chi(s)\chi(g)/\chi(1)$. This includes $s=1$ and $g=1$ and follows by tracing the
class-sum operator after multiplication by the operator of $g$.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central characters)][breuerCTBlocks]. -/
public theorem sum_charFun_translate {G : Type} [Group G] [Fintype G]
    (c : Irr G) (t g : G) :
    ∑ x ∈ conjClass t, Irr.charFun G c (x * g) =
      ((conjClass t).card * Irr.charFun G c t / Irr.charFun G c 1) * Irr.charFun G c g := by
  let V := (Irr.repBundle G c).val
  have hsimp : CategoryTheory.Simple V := (Irr.repBundle G c).property
  let ρ : Representation ℂ G V := V.ρ
  have hirr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
  have hne : ρ.character 1 ≠ 0 := by
    have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  obtain ⟨s, hs⟩ := sum_character_mul ρ t
  have hclass (x : G) (hx : x ∈ conjClass t) : ρ.character x = ρ.character t := by
    obtain ⟨a, ha⟩ := isConj_iff.mp (mem_conjClass_iff.mp hx)
    rw [← ha, Representation.char_conj]
  have hs' : s = (conjClass t).card * ρ.character t / ρ.character 1 := by
    apply (eq_div_iff hne).mpr
    simpa only [mul_one, Finset.sum_congr rfl hclass, Finset.sum_const, nsmul_eq_mul] using
      (hs 1).symm
  simp only [Irr.charFun_eq_repBundle_char]
  exact (hs g).trans (congrArg (· * ρ.character g) hs')

private theorem odd_product {G : Type*} [Group G] [Fintype G] {t x y : G}
    (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (hx : x ∈ conjClass t) (hy : y ∈ conjClass t) : Odd (orderOf (x * y)) := by
  obtain ⟨d, hd⟩ := isConj_iff.mp (mem_conjClass_iff.mp hy)
  let f := MulAut.conj d
  have hfy : f y = t := hd
  have hf : IsConj t (f x) := (mem_conjClass_iff.mp (conj_mem_conjClass t d x hx)).symm
  have ho := odd_order_product_of_isolated ht hf hi
  rwa [← hfy, ← map_mul, MulEquiv.orderOf_eq] at ho

private theorem character_double_sum {G : Type} [Group G] [Fintype G] (t g : G) (c : Irr G) :
    let χ := Irr.charFun G c
    ∑ y ∈ conjClass t, ∑ x ∈ conjClass t, χ 1 * χ (x * (y * g)) =
      ((conjClass t).card : ℂ) ^ 2 * (χ t ^ 2 / χ 1 * χ g) := by
  intro χ
  let a := ((conjClass t).card : ℂ) * χ t / χ 1
  have h (y : G) : ∑ x ∈ conjClass t, χ (x * y) = a * χ y := sum_charFun_translate c t y
  simp_rw [← Finset.mul_sum, h, ← Finset.mul_sum, h]
  dsimp only [a]
  by_cases hzero : χ 1 = 0
  · simp [hzero]
  · field_simp

/-- **Ordinary character vanishing on even elements.** Let $t$ be an involution of a finite group
$G$ such that none of its distinct conjugates commutes with $t$. For each $g$ of even order,
$\sum_{\chi\in\mathrm{Irr}(G)} \chi(t)^2\chi(g)/\chi(1)=0$. Here all ordinary irreducible complex
characters are included. This follows by applying regular-character orthogonality to the odd-order
products of two conjugates.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and
Generalizations of Glauberman's $Z^*$-Theorem*
(odd-product criterion, p. 714)][flavellrobinson2000fixed]. -/
public theorem character_sum_zero_of_even {G : Type} [Group G] [Fintype G] (t g : G)
    (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (hg : Even (orderOf g)) :
    ∑ c : Irr G, Irr.charFun G c t ^ 2 / Irr.charFun G c 1 * Irr.charFun G c g = 0 := by
  classical
  have hxy (x : G) (hx : x ∈ conjClass t) (y : G) (hy : y ∈ conjClass t) : x * (y * g) ≠ 1 := by
    intro h
    rw [← mul_assoc, mul_eq_one_iff_eq_inv] at h
    have ho := odd_product ht hi hx hy
    rw [h, orderOf_inv] at ho
    exact (Nat.not_even_iff_odd.mpr ho) hg
  have hdouble : ∑ y ∈ conjClass t, ∑ x ∈ conjClass t, ∑ c : Irr G,
      Irr.charFun G c 1 * Irr.charFun G c (x * (y * g)) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    exact regular_character_vanishes G _ (hxy x hx y hy)
  have hswap : ∀ y : G, (∑ x ∈ conjClass t, ∑ c : Irr G,
      Irr.charFun G c 1 * Irr.charFun G c (x * (y * g))) = _ := fun _ ↦ Finset.sum_comm
  simp_rw [hswap] at hdouble
  rw [Finset.sum_comm] at hdouble
  simp_rw [character_double_sum, ← Finset.mul_sum] at hdouble
  have hpos : 0 < (conjClass t).card := Finset.card_pos.mpr
    ⟨t, mem_conjClass_iff.mpr (IsConj.refl t)⟩
  exact (mul_eq_zero.mp hdouble).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos.ne'))

/-- **Projection by column orthogonality.** Suppose $G$ is finite and $t$ is an involution
commuting with no distinct conjugate. Fix $g\in G$ and a set $B$ of ordinary irreducible
characters. If $\sum_{\chi\in B}\chi(h)\chi(g)=0$ for every odd-order element $h$, then
$\sum_{\chi\in B}\chi(t)^2\chi(g)/\chi(1)=0$. The argument averages those column sums over
products of conjugates of $t$ and applies also to the empty set of characters.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and
Generalizations of Glauberman's $Z^*$-Theorem*
(odd-product criterion, p. 714)][flavellrobinson2000fixed]. -/
public theorem character_subsum_zero_of_column_orthogonality {G : Type} [Group G] [Finite G]
    (B : Finset (Irr G)) (t g : G) (ht : orderOf t = 2)
    (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (hor : ∀ h : G, Odd (orderOf h) → ∑ c ∈ B, Irr.charFun G c h * Irr.charFun G c g = 0) :
    ∑ c ∈ B, Irr.charFun G c t ^ 2 / Irr.charFun G c 1 * Irr.charFun G c g = 0 := by
  classical
  let enumeration : Fintype G := Fintype.ofFinite G
  have hprod (c : Irr G) : ∑ y ∈ conjClass t, ∑ x ∈ conjClass t, Irr.charFun G c (x * y) =
      ((conjClass t).card : ℂ) ^ 2 * (Irr.charFun G c t ^ 2 / Irr.charFun G c 1) := by
    have hclass (y : G) (hy : y ∈ conjClass t) : Irr.charFun G c y = Irr.charFun G c t := by
      obtain ⟨a, ha⟩ := isConj_iff.mp (mem_conjClass_iff.mp hy)
      rw [← Irr.charFun_repBundle, ← ha, FDRep.char_conj]
    simp_rw [sum_charFun_translate]
    rw [← Finset.mul_sum, Finset.sum_congr rfl hclass, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum : ∑ y ∈ conjClass t, ∑ x ∈ conjClass t, ∑ c ∈ B,
      Irr.charFun G c (x * y) * Irr.charFun G c g = 0 := by
    exact Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x hx ↦
      hor _ (odd_product ht hi hx hy)
  have hswap (y : G) : (∑ x ∈ conjClass t, ∑ c ∈ B,
      Irr.charFun G c (x * y) * Irr.charFun G c g) = _ := Finset.sum_comm
  simp_rw [hswap] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.sum_mul, hprod, mul_assoc, ← Finset.mul_sum] at hsum
  have hpos : 0 < (conjClass t).card := Finset.card_pos.mpr
    ⟨t, mem_conjClass_iff.mpr (IsConj.refl t)⟩
  exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos.ne'))

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
