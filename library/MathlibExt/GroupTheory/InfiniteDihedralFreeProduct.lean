/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MathlibExt.GroupTheory.DihedralPresentations

/-!
# The free product of two groups of order two

In the presentation of the infinite dihedral group by two reflections, the relators are the squares
of the two generators. Hence this presentation has the universal property of the free product of two
groups of order two. The two generators of the free product go to reflections and their product goes
to a generator of the rotations. The semidirect product is then read off in the dihedral group.
-/

open Monoid.Coprod Multiplicative

/- An element whose square is trivial is the image of the generator of a group of order two. -/
private theorem exists_hom_zmod_two {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) :
    ∃ f : Multiplicative (ZMod 2) →* G, f (ofAdd 1) = g := by
  have h : zmultiplesHom (Additive G) (.ofMul g) (2 : ℕ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact congrArg Additive.ofMul hg
  refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift 2 ⟨_, h⟩), ?_⟩
  have h1 := ZMod.lift_coe 2 ⟨_, h⟩ 1
  rw [Int.cast_one, zmultiplesHom_apply, one_zsmul] at h1
  exact congrArg Additive.toMul h1

/- A homomorphism from a group of order two is determined by the image of the generator. -/
private theorem hom_ext_zmod_two {G : Type*} [Group G] {f g : Multiplicative (ZMod 2) →* G}
    (h : f (ofAdd 1) = g (ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x.toAdd with hx | hx
  · rw [show x = 1 from hx, map_one, map_one]
  · rw [show x = ofAdd 1 from hx, h]

/-- **The infinite dihedral group as a free product of two groups of order two.** Let $a$ and $b$ be
the generators of the two factors of $(ℤ/2) * (ℤ/2)$. There is an isomorphism from this free product
to the infinite dihedral group $D_0$ that sends $a$ and $b$ to the reflections $s_0$ and $s_1$. The
element $ab$ has infinite order and $a$ has order two. The free product is the internal semidirect
product of $⟨ab⟩$ and $⟨a⟩$: the subgroup $⟨ab⟩$ is normal, the two subgroups are complements, and
$a x a^{-1} = x^{-1}$ for every $x$ in $⟨ab⟩$.

See also Allen Hatcher, Algebraic Topology, Chapter 1, Cambridge University Press (2002) (not read;
unverified), and Clara Löh, Geometric Group Theory, Universität Regensburg, version of July 29, 2022
(not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.Coprod.infiniteDihedral_zmod_two :
    let a : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 2) := inl (ofAdd 1)
    let b : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 2) := inr (ofAdd 1)
    (∃ e : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 2) ≃* DihedralGroup 0,
        e a = .sr 0 ∧ e b = .sr 1) ∧
      ¬IsOfFinOrder (a * b) ∧ orderOf a = 2 ∧
      (Subgroup.zpowers (a * b)).Normal ∧
      (Subgroup.zpowers (a * b)).IsComplement' (Subgroup.zpowers a) ∧
      ∀ x ∈ Subgroup.zpowers (a * b), a * x * a⁻¹ = x⁻¹ := by
  intro a b
  -- The presentation by two reflections has the universal property of the free product.
  let P := PresentedGroup (DihedralGroup.reflectionRelators 0)
  have hr (i : Bool) : (.of i : P) ^ 2 = 1 := by
    refine (map_pow (PresentedGroup.mk _) (.of i) 2).symm.trans (PresentedGroup.one_of_mem ?_)
    cases i <;> simp [DihedralGroup.reflectionRelators]
  obtain ⟨f, hf⟩ := exists_hom_zmod_two (hr false)
  obtain ⟨g, hg⟩ := exists_hom_zmod_two (hr true)
  have ha : a ^ 2 = 1 := by
    rw [← map_pow, show (ofAdd (1 : ZMod 2)) ^ 2 = 1 by decide, map_one]
  have hb : b ^ 2 = 1 := by
    rw [← map_pow, show (ofAdd (1 : ZMod 2)) ^ 2 = 1 by decide, map_one]
  have hq : ∀ r ∈ DihedralGroup.reflectionRelators 0,
      FreeGroup.lift (fun i => if i then b else a) r = 1 := by
    simp [DihedralGroup.reflectionRelators, ha, hb]
  let e := ((lift f g).toMulEquiv (PresentedGroup.toGroup hq)
    (Monoid.Coprod.hom_ext
      (hom_ext_zmod_two (by simp [hf, a])) (hom_ext_zmod_two (by simp [hg, b])))
    (PresentedGroup.ext fun i => by cases i <;> simp [hf, hg, a, b])).trans
      (DihedralGroup.reflectionEquiv 0)
  have hea : e a = .sr 0 := by
    change DihedralGroup.reflectionEquiv 0 (lift f g a) = _
    rw [lift_apply_inl, hf]
    exact (DihedralGroup.presentations 0).2.2.1
  have heb : e b = .sr 1 := by
    change DihedralGroup.reflectionEquiv 0 (lift f g b) = _
    rw [lift_apply_inr, hg]
    exact (DihedralGroup.presentations 0).2.2.2.1
  have hab : e (a * b) = .r 1 := by rw [map_mul, hea, heb, DihedralGroup.sr_mul_sr, sub_zero]
  have hpow (k : ℤ) : e ((a * b) ^ k) = .r (Int.cast k) := by
    rw [map_zpow, hab, DihedralGroup.r_one_zpow]
  -- The rotations are the powers of `a * b`, and the reflections are these powers times `a`.
  have hform (y : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 2)) :
      ∃ k : ℤ, y = (a * b) ^ k ∨ y = (a * b) ^ k * a := by
    rcases hy : e y with i | i <;> obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    · exact ⟨k, .inl (e.injective (by rw [hy, hpow]))⟩
    · exact ⟨-k, .inr (e.injective (by
        rw [hy, map_mul, hpow, hea, DihedralGroup.r_mul_sr, Int.cast_neg, zero_sub, neg_neg]))⟩
  have hinv : ∀ x ∈ Subgroup.zpowers (a * b), a * x * a⁻¹ = x⁻¹ := by
    rintro _ ⟨k, rfl⟩
    apply e.injective
    rw [map_mul, map_mul, map_inv, map_inv, hpow, hea, DihedralGroup.inv_sr, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zero_add, zero_sub]
  refine ⟨⟨e, hea, heb⟩, ?_, ?_, ⟨fun x hx y => ?_⟩, ?_, hinv⟩
  · rw [← orderOf_eq_zero_iff, ← e.orderOf_eq, hab, DihedralGroup.orderOf_r_one]
  · rw [← e.orderOf_eq, hea, DihedralGroup.orderOf_sr]
  · obtain ⟨k, rfl | rfl⟩ := hform y
    · exact mul_mem (mul_mem ⟨k, rfl⟩ hx) (inv_mem ⟨k, rfl⟩)
    · rw [show (a * b) ^ k * a * x * ((a * b) ^ k * a)⁻¹ =
        (a * b) ^ k * (a * x * a⁻¹) * ((a * b) ^ k)⁻¹ by simp [mul_assoc], hinv x hx]
      exact mul_mem (mul_mem ⟨k, rfl⟩ (inv_mem hx)) (inv_mem ⟨k, rfl⟩)
  · refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (Subgroup.disjoint_def.mpr ?_)
      (Set.eq_univ_of_forall fun y => ?_)
    · rintro _ ⟨k, rfl⟩ ⟨m, hm⟩
      obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
      · rw [← hm]
        simp [zpow_mul, ha]
      · have h := congrArg e hm
        simp [zpow_add, zpow_mul, ha, hpow, hea] at h
    · obtain ⟨k, rfl | rfl⟩ := hform y
      · exact ⟨_, ⟨k, rfl⟩, 1, one_mem _, mul_one _⟩
      · exact ⟨_, ⟨k, rfl⟩, a, Subgroup.mem_zpowers a, rfl⟩
