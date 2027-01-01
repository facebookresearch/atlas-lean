/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Lifting an isomorphism across restriction

For an additive functor preserving monomorphisms and epimorphisms between abelian
categories, consider diagrams with no nonzero subobjects or quotients killed by the
functor at any object. A natural isomorphism of their images lifts if each component
comes from a span whose first leg becomes invertible.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (R : A ⥤ B)

private def noSub (Y : A) : Prop :=
  ∀ (Z : A) (i : Z ⟶ Y), Mono i → IsZero (R.obj Z) → IsZero Z

private def noQuot (X : A) : Prop :=
  ∀ (Z : A) (p : X ⟶ Z), Epi p → IsZero (R.obj Z) → IsZero Z

variable [R.PreservesEpimorphisms] [R.PreservesMonomorphisms]

private lemma vanishes {X Y : A} (hY : noSub R Y) (f : X ⟶ Y) (hf : R.map f = 0) :
    f = 0 := by
  have he : R.map (image.ι f) = 0 := by
    rw [← cancel_epi (R.map (factorThruImage f)), ← R.map_comp, image.fac, hf, comp_zero]
  have hi := hY _ (image.ι f) inferInstance (IsZero.of_mono_eq_zero _ he)
  exact (image.fac f).symm.trans (by rw [hi.eq_zero_of_src (image.ι f), comp_zero])

variable [R.Additive]

omit [R.PreservesMonomorphisms] in
private lemma detectsEpi {X Y : A} (hY : noQuot R Y) (p : X ⟶ Y) (hp : IsIso (R.map p)) :
    Epi p := by
  have he : R.map (cokernel.π p) = 0 := by
    rw [← cancel_epi (R.map p), ← R.map_comp, cokernel.condition, R.map_zero, comp_zero]
  have hc := hY _ (cokernel.π p) inferInstance (IsZero.of_epi_eq_zero _ he)
  exact Abelian.epi_of_cokernel_π_eq_zero p (hc.eq_zero_of_tgt _)

private lemma liftIso {X Y : A} (hx : noSub R X) (hx' : noQuot R X)
    (hy : noSub R Y) (hy' : noQuot R Y) (e : R.obj X ≅ R.obj Y)
    (span : ∃ (P : A) (p : P ⟶ X) (q : P ⟶ Y), IsIso (R.map p) ∧ R.map p ≫ e.hom = R.map q) :
    ∃ i : X ≅ Y, R.map i.hom = e.hom := by
  obtain ⟨P, p, q, hp, h⟩ := span
  have := detectsEpi R hx' p hp
  have hk : kernel.ι p ≫ q = 0 := by
    apply vanishes R hy
    rw [R.map_comp, ← h, ← Category.assoc, ← R.map_comp, kernel.condition, R.map_zero, zero_comp]
  let f := Abelian.epiDesc p q hk
  have hf : R.map f = e.hom := by
    rw [← cancel_epi (R.map p), ← R.map_comp, h]
    exact congrArg R.map (Abelian.comp_epiDesc p q hk)
  have : IsIso (R.map f) := hf.symm ▸ e.isIso_hom
  have := detectsEpi R hy' f this
  have : Mono f := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W k hk
    apply vanishes R hx
    rw [← cancel_mono (R.map f), ← R.map_comp, hk, R.map_zero, zero_comp]
  have := isIso_of_mono_of_epi f
  exact ⟨asIso f, hf⟩

/-- Let `R` be an additive functor preserving monos and epis between abelian categories.
Suppose the objects of two diagrams have no nonzero subobjects or quotients killed by
`R`. A natural isomorphism after applying `R` lifts to a natural isomorphism if each
component is represented by a span whose first leg becomes invertible under `R`. -/
theorem isoOfSpans {I : Type*} [Category* I] (J J' : I ⥤ A) (e : J ⋙ R ≅ J' ⋙ R)
    (hs : ∀ i Z (f : Z ⟶ J.obj i), Mono f → IsZero (R.obj Z) → IsZero Z)
    (hq : ∀ i Z (f : J.obj i ⟶ Z), Epi f → IsZero (R.obj Z) → IsZero Z)
    (hs' : ∀ i Z (f : Z ⟶ J'.obj i), Mono f → IsZero (R.obj Z) → IsZero Z)
    (hq' : ∀ i Z (f : J'.obj i ⟶ Z), Epi f → IsZero (R.obj Z) → IsZero Z)
    (span : ∀ i, ∃ (P : A) (p : P ⟶ J.obj i) (q : P ⟶ J'.obj i),
      IsIso (R.map p) ∧ R.map p ≫ e.hom.app i = R.map q) :
    ∃ α : J ≅ J', ∀ i, R.map (α.hom.app i) = e.hom.app i := by
  choose a ha using fun i => liftIso R (X := J.obj i) (Y := J'.obj i)
    (hs i) (hq i) (hs' i) (hq' i) (e.app i) (span i)
  refine ⟨NatIso.ofComponents a ?_, ha⟩
  intro i k f
  apply sub_eq_zero.mp
  apply vanishes R (hs' k)
  rw [R.map_sub, R.map_comp, R.map_comp, ha, ha, sub_eq_zero]
  exact e.hom.naturality f

end MathlibExt.AlgebraicGeometry.IntermediateExtension
