/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import MathlibExt.KTheory.Waldhausen.K0.Pushout

/-! # An integer pushout square and its Waldhausen K₀ relation -/

open CategoryTheory Limits ZeroObject WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0.Pushout

-- This local instance is adapted from `MathlibExtTest.KTheory.Waldhausen.K0.BasicTests`.
private local instance : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl (0 : AddCommGrpCat))
  cofibration_pushout i hi _ f := by
    have : Mono i := hi
    exact ⟨pushout f i, pushout.inl f i, pushout.inr f i, IsPushout.of_hasPushout f i,
      Abelian.mono_pushout_of_mono_g f i⟩

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev Z₂ := AddCommGrpCat.of (ℤ × ℤ)
private abbrev Z₃ := AddCommGrpCat.of (ℤ × ℤ × ℤ)

private def diag : Z ⟶ Z₂ := AddCommGrpCat.ofHom
  { toFun := fun x ↦ (x, x)
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

private def timesTwoThree : Z ⟶ Z₂ := AddCommGrpCat.ofHom
  { toFun := fun x ↦ (2 * x, 3 * x)
    map_zero' := rfl
    map_add' := by
      intro x y
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega }

private def j : Z₂ ⟶ Z₃ := AddCommGrpCat.ofHom
  { toFun := fun x ↦ (x.1, x.2, 0)
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

private def b : Z₂ ⟶ Z₃ := AddCommGrpCat.ofHom
  { toFun := fun x ↦ (2 * x.1, 3 * x.1, x.2 - x.1)
    map_zero' := rfl
    map_add' := by
      intro x y
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega }

/-- Every point of `ℤ³` is the sum of a point from `j` and the image under `b`
of a point `(0,w)`. The cocone equation dictates the value on the other points of `b`. -/
private lemma integerSquare : IsPushout timesTwoThree diag j b := by
  have comm : timesTwoThree ≫ j = diag ≫ b := by
    apply AddCommGrpCat.ext
    intro x
    change (2 * x, 3 * x, 0) = (2 * x, 3 * x, x - x)
    rw [sub_self]
  let desc (s : PushoutCocone timesTwoThree diag) : Z₃ ⟶ s.pt := AddCommGrpCat.ofHom
    { toFun := fun x ↦ s.inl (x.1, x.2.1) + s.inr (0, x.2.2)
      map_zero' := by
        change s.inl (0 : Z₂) + s.inr (0 : Z₂) = 0
        rw [map_zero, map_zero, add_zero]
      map_add' := by
        intro x y
        change s.inl ((x.1, x.2.1) + (y.1, y.2.1)) + s.inr ((0, x.2.2) + (0, y.2.2)) = _
        rw [map_add, map_add]
        ac_rfl }
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm desc ?_ ?_ ?_)
  · intro s
    apply AddCommGrpCat.ext
    intro x
    change s.inl x + s.inr (0 : Z₂) = s.inl x
    simp
  · intro s
    apply AddCommGrpCat.ext
    intro x
    have hs := congrArg (fun k : Z ⟶ s.pt ↦ k x.1) s.condition
    change s.inl (2 * x.1, 3 * x.1) = s.inr (x.1, x.1) at hs
    change s.inl (2 * x.1, 3 * x.1) + s.inr (0, x.2 - x.1) = s.inr x
    rw [hs, ← map_add]
    congr 1
    exact Prod.ext (add_zero _) (by change x.1 + (x.2 - x.1) = x.2; omega)
  · intro s m hl hr
    apply AddCommGrpCat.ext
    intro x
    have h₁ := congrArg (fun k : Z₂ ⟶ s.pt ↦ k (x.1, x.2.1)) hl
    have h₂ := congrArg (fun k : Z₂ ⟶ s.pt ↦ k (0, x.2.2)) hr
    change m (x.1, x.2.1, 0) = s.inl (x.1, x.2.1) at h₁
    change m (2 * 0, 3 * 0, x.2.2 - 0) = s.inr (0, x.2.2) at h₂
    simp only [mul_zero, sub_zero] at h₂
    change m x = s.inl (x.1, x.2.1) + s.inr (0, x.2.2)
    rw [← h₁, ← h₂, ← map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)

private lemma diag_cofibration : IsCofibration diag := by
  change Mono diag
  exact (AddCommGrpCat.mono_iff_injective diag).mpr fun _ _ h ↦ congrArg Prod.fst h

private theorem integerSquareRelation :
    (K0.mk Z₃ : K0 AddCommGrpCat) + K0.mk Z = K0.mk Z₂ + K0.mk Z₂ :=
  K0.mk_add_mk_eq_of_isPushout integerSquare diag_cofibration

private def q : Z₂ ⟶ Z := AddCommGrpCat.ofHom
  { toFun := fun x ↦ x.2 - x.1
    map_zero' := rfl
    map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; omega }

private def q' : Z₃ ⟶ Z := AddCommGrpCat.ofHom
  { toFun := fun x ↦ -x.2.2
    map_zero' := rfl
    map_add' := by intro x y; simp only [Prod.snd_add, neg_add] }

private def sectionQ' : Z ⟶ Z₃ := AddCommGrpCat.ofHom
  { toFun := fun n ↦ (0, 0, -n)
    map_zero' := rfl
    map_add' := by
      intro x y
      change (0, 0, -(x + y)) = (0, 0, -x + -y)
      rw [neg_add] }

private lemma lowerCofiber : IsPushout (0 : Z₂ ⟶ (0 : AddCommGrpCat)) j 0 q' := by
  have comm : (0 : Z₂ ⟶ (0 : AddCommGrpCat)) ≫ (0 : (0 : AddCommGrpCat) ⟶ Z) = j ≫ q' := by
    apply AddCommGrpCat.ext
    intro x
    change (0 : ℤ) = -0
    simp
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
    (fun s ↦ sectionQ' ≫ s.inr) ?_ ?_ ?_)
  · intro s
    exact (isZero_zero _).eq_of_src _ _
  · intro s
    apply AddCommGrpCat.ext
    intro x
    have hu := congrArg (fun k : Z₂ ⟶ s.pt ↦ k (x.1, x.2.1)) s.condition
    change s.inl (0 : (0 : AddCommGrpCat)) = s.inr (x.1, x.2.1, 0) at hu
    rw [map_zero] at hu
    change s.inr (0, 0, - -x.2.2) = s.inr x
    rw [neg_neg]
    calc
      s.inr (0, 0, x.2.2) = s.inr (x.1, x.2.1, 0) + s.inr (0, 0, x.2.2) := by
        rw [← hu, zero_add]
      _ = s.inr x := by
        rw [← map_add]
        congr 1
        exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
  · intro s m _ hm
    apply AddCommGrpCat.ext
    intro x
    have hx := congrArg (fun k : Z₃ ⟶ s.pt ↦ k (0, 0, -x)) hm
    change m (- -x) = s.inr (0, 0, -x) at hx
    change m x = s.inr (0, 0, -x)
    simpa only [neg_neg] using hx

private lemma outerCofiber : IsPushout (0 : Z ⟶ (0 : AddCommGrpCat)) diag 0 (b ≫ q') := by
  simpa only [comp_zero] using (integerSquare.flip.paste_vert lowerCofiber.flip).flip

private def negZ : Z ≅ Z where
  hom := AddCommGrpCat.ofHom
    { toFun := fun n ↦ -n, map_zero' := rfl, map_add' := neg_add }
  inv := AddCommGrpCat.ofHom
    { toFun := fun n ↦ -n, map_zero' := rfl, map_add' := neg_add }
  hom_inv_id := by apply AddCommGrpCat.ext; intro n; exact neg_neg n
  inv_hom_id := by apply AddCommGrpCat.ext; intro n; exact neg_neg n

private lemma upperCofiber : IsPushout (0 : Z ⟶ (0 : AddCommGrpCat)) diag 0 q := by
  refine outerCofiber.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) negZ
    (by simp) (by simp) (by simp) ?_
  apply AddCommGrpCat.ext
  intro x
  change - -(x.2 - x.1) = x.2 - x.1
  exact neg_neg _

/-- The comparison preserves the specified legs and is negation, not the identity. -/
private theorem integerCofiberComparison :
    ∃ e : Z ≅ Z, (0 : (0 : AddCommGrpCat) ⟶ Z) ≫ e.hom = 0 ∧
      q ≫ e.hom = b ≫ q' ∧ e.hom = negZ.hom := by
  refine ⟨upperCofiber.isoIsPushout _ _ outerCofiber,
    upperCofiber.inl_isoIsPushout_hom _ _ outerCofiber,
    upperCofiber.inr_isoIsPushout_hom _ _ outerCofiber, ?_⟩
  apply AddCommGrpCat.ext
  intro n
  have h := congrArg (fun k : Z₂ ⟶ Z ↦ k (0, n))
    (upperCofiber.inr_isoIsPushout_hom _ _ outerCofiber)
  change (upperCofiber.isoIsPushout _ _ outerCofiber).hom (n - 0) = -(n - 0) at h
  change (upperCofiber.isoIsPushout _ _ outerCofiber).hom n = -n
  simpa only [sub_zero] using h

end MathlibExtTest.WaldhausenK0.Pushout
