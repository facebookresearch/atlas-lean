/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Basic.Complex.Basic
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter
import MathlibExt.GroupTheory.GlaubermanZStar.CentralizerFusion

/-!
# The class product identity for the second involution

If a character is constant on products of an element with all conjugates of a second
element, the central class sum gives a multiplicative identity for the character values.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite G] [FiniteDimensional ℂ V] in
private theorem char_eq_of_conj (ρ : Representation ℂ G V) {x y : G} (h : IsConj x y) :
    ρ.character y = ρ.character x := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact ρ.char_conj ..

/-- **Character product on a constant class translate.** Let $\chi$ be the character of a
finite-dimensional irreducible complex representation of a finite group $G$. If $s,t\in G$
satisfy $\chi(vt)=\chi(st)$ for every conjugate $v$ of $s$, then
$\chi(s)\chi(t)=\chi(1)\chi(st)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof of Theorem 15.1, pp. 326–327)][dade1971blocknotes]. -/
public theorem character_product_of_constant (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {s t : G} (h : ∀ v, IsConj s v → ρ.character (v * t) = ρ.character (s * t)) :
    ρ.character s * ρ.character t = ρ.character 1 * ρ.character (s * t) := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let C := conjClass s
  obtain ⟨a, ha⟩ := exists_scalar_of_central ρ (classSum C) (classSum_central' s)
  have hA : ∑ x ∈ C, ρ x = a • (1 : Module.End ℂ V) := by
    have hel : ρ.asAlgebraHom (classSum C) = a • (1 : Module.End ℂ V) := LinearMap.ext (ha ·)
    simpa only [classSum, map_sum, Representation.asAlgebraHom_of] using hel
  have ht (z : G) : ∑ x ∈ C, ρ.character (x * z) = a * ρ.character z := by
    have he := congrArg (fun L : Module.End ℂ V ↦ LinearMap.trace ℂ V (L * ρ z)) hA
    simpa only [Representation.character, Finset.sum_mul, map_sum, ρ.map_mul, smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul] using he
  have havg (z : G) (v : ℂ) (hv : ∀ x ∈ C, ρ.character (x * z) = v) :
      (C.card : ℂ) * v = a * ρ.character z := by
    rw [← ht, Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
  have h₁ := havg 1 (ρ.character s) (fun x hx ↦ by
    simpa using char_eq_of_conj ρ (mem_conjClass_iff.mp hx).symm)
  have h₂ := havg t (ρ.character (s * t)) (fun x hx ↦ h x (mem_conjClass_iff.mp hx).symm)
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨s, mem_conjClass_iff.mpr (IsConj.refl s)⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne' : (C.card : ℂ) ≠ 0)
  calc
    (C.card : ℂ) * (ρ.character s * ρ.character t) = (a * ρ.character 1) * ρ.character t := by
      rw [← mul_assoc, h₁]
    _ = ρ.character 1 * (a * ρ.character t) := by ac_rfl
    _ = (C.card : ℂ) * (ρ.character 1 * ρ.character (s * t)) := by rw [← h₂]; ac_rfl

open Subgroup in
/-- **Character saturation from centralizer restriction.** Let $G$ be finite, $\chi$ an
irreducible complex character, and $t,s$ distinct commuting elements squaring to one. Assume
$t$ has no distinct commuting conjugate. In every involution centralizer containing $t$,
assume all commutators with $t$ lie in a single odd normal subgroup. Also suppose that for
every involution $z$ and each $y$ in an odd normal subgroup of its centralizer one has
$\chi(zy)=\chi(z)$. If $s\ne1$ and $\chi(s)\ne0$, then $\chi(t)=\pm\chi(1)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11 and the deduction of (15.14))][dade1971blocknotes]. -/
public theorem char_eq_degree_or_neg_of_restriction (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {t s : G} (ht : t * t = 1) (hs : s * s = 1) (hs1 : s ≠ 1) (hst : s ≠ t) (hc : Commute s t)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (hlocal : ∀ z : G, orderOf z = 2 → ∀ hz : t ∈ centralizer ({z} : Set G),
      ∃ N : Subgroup (centralizer ({z} : Set G)), N.Normal ∧ Odd (Nat.card N) ∧
        ∀ g, g * ⟨t, hz⟩ * g⁻¹ * (⟨t, hz⟩ : centralizer ({z} : Set G))⁻¹ ∈ N)
    (hrestr : ∀ z : G, orderOf z = 2 → ∀ N : Subgroup (centralizer ({z} : Set G)),
      N.Normal → Odd (Nat.card N) → ∀ y : N, ρ.character (z * y.val.val) = ρ.character z)
    (hn : ρ.character s ≠ 0) :
    ρ.character t = ρ.character 1 ∨ ρ.character t = -ρ.character 1 := by
  have prod (x : G) (hx : x * x = 1) (hne : x ≠ t) (hxt : Commute x t) :
      ρ.character x * ρ.character t = ρ.character 1 * ρ.character (x * t) := by
    apply character_product_of_constant
    intro v hxv
    obtain ⟨z, hz, hcz, _, N, hN, ho, y, he⟩ := exists_local_product ht hx hne hxt hxv hiso hlocal
    rw [he, hrestr z hz N hN ho y, char_eq_of_conj ρ hcz, hxt.eq]
  have h₁ := prod s hs hst hc
  have hsq : (s * t) * (s * t) = 1 := by rw [hc.symm.mul_mul_mul_comm, hs, ht, one_mul]
  have hne : s * t ≠ t := fun h ↦ hs1 (mul_right_cancel (h.trans (one_mul t).symm))
  have h₂ := prod (s * t) hsq hne (hc.mul_left (Commute.refl t))
  rw [mul_assoc s, ht, mul_one] at h₂
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  apply mul_left_cancel₀ hn
  calc
    ρ.character s * ρ.character t ^ 2 = (ρ.character s * ρ.character t) * ρ.character t := by
      rw [sq, mul_assoc]
    _ = ρ.character 1 * (ρ.character 1 * ρ.character s) := by rw [h₁, mul_assoc, h₂]
    _ = ρ.character s * ρ.character 1 ^ 2 := by rw [sq]; ac_rfl

end MathlibExt.GroupTheory.GlaubermanZStar
