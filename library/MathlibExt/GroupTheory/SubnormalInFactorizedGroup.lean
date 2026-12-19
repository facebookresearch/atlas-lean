/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Subnormal subgroups of both factors of a product (Kourovka Notebook Problem 9.64)

Consider countably many three-point sets. The restricted wreath product permutes the sets
arbitrarily and permutes their points in finitely many coordinates. The two factors stabilize
respectively a constant coloring and a coloring in which each color occurs infinitely often.
A transposition at a coordinate where both colors agree generates the counterexample.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.64 (Ya. P.
Sysak). UnsolvedMath record UM-00700597 (`KOU-9.64`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SubnormalInFactorizedGroupKourovka9Problem64Wanted

open scoped Pointwise

/-- Kourovka 9.64 (Ya. P. Sysak): in a group `G = AB`, every subgroup `N ≤ A ∩ B` that is subnormal
in `A` and in `B` is subnormal in `G`. -/
def subnormalInBothFactorsSubnormal : Prop :=
  ∀ (G : Type) [Group G] (A B N : Subgroup G), (A : Set G) * (B : Set G) = Set.univ → N ≤ A ⊓ B →
    (N.subgroupOf A).IsSubnormal → (N.subgroupOf B).IsSubnormal → N.IsSubnormal

open Equiv Subgroup

private abbrev Color := Fin 3
private abbrev I := ℕ × Color
private abbrev S := Perm Color
private abbrev Coloring := I → Color
private abbrev origin : I := (0, 0)
private abbrev reference : Coloring := Prod.snd
private abbrev plain : Coloring := fun _ => 0

-- The base of the restricted wreath product consists of finitely supported local permutations.
private def lamps : Subgroup (I → S) where
  carrier := {u | {i | u i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {u v} hu hv := (hu.union hv).subset (by
    intro i hi
    by_cases h : u i = 1
    · exact Or.inr fun e => hi (by simp [Pi.mul_apply, h, e])
    · exact Or.inl h)
  inv_mem' {u} hu := hu.subset (by intro i hi he; exact hi (by simp [Pi.inv_apply, he]))

private def reindex (p : Perm I) (u : lamps) : lamps :=
  ⟨fun i => u.val (p.symm i), (u.property.image p).subset (by
    intro i hi
    exact ⟨p.symm i, hi, p.apply_symm_apply i⟩)⟩

private def shift : Perm I →* MulAut lamps where
  toFun p :=
    { toFun := reindex p
      invFun := reindex p.symm
      left_inv u := Subtype.ext (funext fun i => by simp [reindex])
      right_inv u := Subtype.ext (funext fun i => by simp [reindex])
      map_mul' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev G := lamps ⋊[shift] Perm I

private instance : MulAction G Coloring where
  smul g f i := g.left.val i (f (g.right.symm i))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private abbrev factor (f : Coloring) := MulAction.stabilizer G f

-- Reindexing preserves infinite multiplicities, and finitely many point changes cannot destroy one.
private lemma infinite_color (g : G) (c : Color) : {i | (g • reference) i = c}.Infinite := by
  have hi : {i : I | reference (g.right.symm i) = c}.Infinite := by
    apply Set.infinite_coe_iff.mp
    apply Infinite.of_injective (fun n : ℕ =>
      (⟨g.right (n, c), by simp⟩ : {i : I // reference (g.right.symm i) = c}))
    intro m n h
    exact congrArg Prod.fst (g.right.injective (Subtype.ext_iff.mp h))
  apply (hi.sdiff g.left.property).mono
  intro i ⟨hc, hs⟩
  have he : g.left.val i = 1 := not_not.mp hs
  change g.left.val i (reference (g.right.symm i)) = c
  simpa [he] using hc

-- Match each color fiber independently by a bijection between countably infinite sets.
private lemma match_colors (g : G) : ∃ p : Perm I, ∀ i, (g • reference) (p i) = reference i := by
  classical
  let f := g • reference
  have fibers (c : Color) : Nonempty ({i // reference i = c} ≃ {i // f i = c}) := by
    let : Infinite {i // reference i = c} := Set.infinite_coe_iff.mpr (infinite_color 1 c)
    let : Infinite {i // f i = c} := Set.infinite_coe_iff.mpr (infinite_color g c)
    exact nonempty_equiv_of_countable
  let e := fun c => (fibers c).some
  exact ⟨(Equiv.sigmaFiberEquiv reference).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)), fun i =>
      (e (reference i) ⟨i, rfl⟩).property⟩

private lemma factorization : (factor plain : Set G) * (factor reference : Set G) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨p, hp⟩ := match_colors g
  let a : G := SemidirectProduct.inr p
  have ha : a ∈ factor plain := rfl
  have he : a • reference = g • reference := funext fun i => by
    change reference (p.symm i) = (g • reference) i
    simpa only [p.apply_symm_apply] using (hp (p.symm i)).symm
  refine ⟨a, ha, a⁻¹ * g, ?_, by simp⟩
  change (a⁻¹ * g) • reference = reference
  rw [mul_smul, ← he, inv_smul_smul]

-- A copy of the symmetric group on three letters in the distinguished coordinate.
private def atOrigin : S →* G := SemidirectProduct.inl.comp
  { toFun := fun s => ⟨fun i => if i = origin then s else 1,
      (Set.finite_singleton origin).subset (by
        intro i hi
        by_contra h
        exact hi (ite_eq_right h))⟩
    map_one' := Subtype.ext (funext fun i => by simp)
    map_mul' s t := Subtype.ext (funext fun i => by by_cases h : i = origin <;> simp [h]) }

private abbrev flip : S := swap 1 2
private abbrev turn : S := swap 0 1 * flip
private abbrev H := zpowers (atOrigin flip)

private lemma flip_le (f : Coloring) (hf : f origin = 0) : H ≤ factor f := by
  apply zpowers_le.mpr
  change (atOrigin flip) • f = f
  funext i
  change (if i = origin then flip else (1 : S)) (f i) = f i
  by_cases hi : i = origin
  · subst i
    rw [ite_eq_left rfl, hf]
    decide
  · simp [hi]

-- The kernel of the coordinate projection in a section stabilizer is abelian: at each
-- coordinate its permutations lie in the two-element stabilizer of the chosen color.
private def proj (f : Coloring) : factor f →* Perm I :=
  SemidirectProduct.rightHom.comp (factor f).subtype

private lemma kernel_comm (f : Coloring) (x y : (proj f).ker) : x * y = y * x := by
  have fixed (z : (proj f).ker) (i : I) : z.val.val.left.val i (f i) = f i := by
    have h := congrFun (MulAction.mem_stabilizer_iff.mp z.val.property) i
    change z.val.val.left.val i (f (z.val.val.right.symm i)) = f i at h
    rw [show z.val.val.right = 1 from z.property] at h
    exact h
  have small : ∀ (c : Color) (a b : S), a c = c → b c = c → a * b = b * a := by decide
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply Subtype.ext
    funext i
    change x.val.val.left.val i * y.val.val.left.val (x.val.val.right.symm i) =
      y.val.val.left.val i * x.val.val.left.val (y.val.val.right.symm i)
    rw [show x.val.val.right = 1 from x.property, show y.val.val.right = 1 from y.property]
    exact small (f i) _ _ (fixed x i) (fixed y i)
  · change x.val.val.right * y.val.val.right = y.val.val.right * x.val.val.right
    rw [show x.val.val.right = 1 from x.property, one_mul, mul_one]

-- Restrict the cyclic group to a section stabilizer, then descend through that kernel.
private lemma inside (f : Coloring) : (H.subgroupOf (factor f)).IsSubnormal := by
  let K := (proj f).ker
  have hle : H.subgroupOf (factor f) ≤ K := by
    have h : H ≤ (SemidirectProduct.rightHom : G →* Perm I).ker := zpowers_le.mpr rfl
    exact fun _ hx => h hx
  have hn : ((H.subgroupOf (factor f)).subgroupOf K).Normal := by
    refine ⟨fun x hx y => ?_⟩
    rwa [kernel_comm f y x, mul_inv_cancel_right]
  exact .step _ K hle (inferInstance : K.Normal).isSubnormal hn

-- If t⁻¹ h t h⁻¹ = t, every normal step containing h must retain t from the group above.
private lemma descend {P : Type*} [Group P] {t h : P} (eqn : t⁻¹ * h * t * h⁻¹ = t)
    {K : Subgroup P} (sn : K.IsSubnormal) : h ∈ K → t ∈ K := by
  induction sn with
  | top => exact fun _ => trivial
  | step J L le _ norm ih =>
    intro hh
    have ht := ih (le hh)
    have hc := norm.conj_mem (⟨h, le hh⟩ : L) hh ((⟨t, ht⟩ : L)⁻¹)
    change t⁻¹ * h * (t⁻¹)⁻¹ ∈ J at hc
    rw [inv_inv] at hc
    rw [← eqn]
    exact J.mul_mem hc (J.inv_mem hh)

/--
Resolved false: Casolo and Dardano give a group `G = UV` with a cyclic subgroup `H` of `U ∩ V` that
is subnormal of defect `2` in `U` and in `V` but not even serial, hence not subnormal, in `G`
(zbMATH review Zbl 1074.20018); the Kourovka Archive answers 9.64 "No, not always" (for finite
groups the answer is yes, by Wielandt). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 9.64 (Ya. P. Sysak); resolution: C. Casolo and U. Dardano, Subnormality in
the join of two subgroups, J. Group Theory 7 (2004), 507-520, zbMATH review Zbl 1074.20018: an
example of a factorized group G = UV with a cyclic subgroup H of U ∩ V that is subnormal of defect 2
in U and in V but not even serial in G; Kourovka Archive of Solved Problems, Problem 9.64: No, not
always, https://doi.org/10.1515/jgth.2004.7.4.507.
-/
theorem subnormalInBothFactorsSubnormal_refuted : ¬ subnormalInBothFactorsSubnormal := by
  intro claim
  have sn := claim G (factor plain) (factor reference) H factorization
    (le_inf (flip_le plain rfl) (flip_le reference rfl)) (inside plain) (inside reference)
  have rel : turn⁻¹ * flip * turn * flip⁻¹ = turn := by decide
  have hrel := congrArg atOrigin rel
  simp only [map_mul, map_inv] at hrel
  have ht := flip_le plain rfl (descend hrel sn (mem_zpowers _))
  have hfix := congrFun (MulAction.mem_stabilizer_iff.mp ht) origin
  change (if origin = origin then turn else (1 : S)) 0 = 0 at hfix
  rw [ite_eq_left rfl] at hfix
  exact (by decide : turn 0 ≠ 0) hfix

end MathlibExt.GroupTheory.SubnormalInFactorizedGroupKourovka9Problem64Wanted
