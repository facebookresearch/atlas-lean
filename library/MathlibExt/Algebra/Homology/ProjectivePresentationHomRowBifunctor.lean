/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationExactHomRowFunctor
public import MathlibExt.Algebra.Homology.PresentationQuotientTargetSquare
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The exact Hom row varies in both the quotient and the target map

Target squares give a functor of exact Hom rows for every actual projective
presentation. Quotient morphisms give natural transformations between those
functors in the opposite direction. The mixed square retains both original
maps, yielding one bifunctor rather than independently chosen comparison maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits Opposite

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- An actual projective presentation gives the full exact Hom row functor on target arrows. -/
def projectivePresentationTargetRowFunctor (P : ProjectiveQuotientPresentationCategory D) :
    Arrow D ⥤ ShortComplex (ModuleCat.{v} ℤ) where
  obj B := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    exact P.sequence.presentationLiftObstructionRow B.hom P.shortExact
  map {B B'} a := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    exact P.sequence.presentationLiftObstructionRowMap B.hom B'.hom a.left a.right
      a.w.symm P.shortExact
  map_id B := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    exact P.sequence.presentationLiftObstructionRowMap_id B.hom P.shortExact
  map_comp {B B' B''} a b := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    exact P.sequence.presentationLiftObstructionRowMap_comp B.hom B'.hom a.left a.right
      a.w.symm P.shortExact B''.hom b.left b.right b.w.symm

/-- Quotient morphisms give natural transformations for all original target squares. -/
def projectivePresentationTargetRowMap {P Q : ProjectiveQuotientPresentationCategory D}
    (q : Q.sequence.X₃ ⟶ P.sequence.X₃) :
    projectivePresentationTargetRowFunctor P ⟶ projectivePresentationTargetRowFunctor Q where
  app B := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    letI : Projective Q.sequence.X₂ := Q.middleProjective
    exact projectivePresentationQuotientRowMap B.hom Q.shortExact P.shortExact q
  naturality {B B'} a := by
    letI : Projective P.sequence.X₂ := P.middleProjective
    letI : Projective Q.sequence.X₂ := Q.middleProjective
    exact (projectivePresentationQuotientRowMap_target_square B.hom B'.hom a.left a.right
      a.w.symm Q.shortExact P.shortExact q).symm

/-- The exact Hom row is a bifunctor of opposite quotient morphisms and original target arrows. -/
def projectivePresentationHomRowBifunctor :
    (ProjectiveQuotientPresentationCategory D)ᵒᵖ ⥤
      Arrow D ⥤ ShortComplex (ModuleCat.{v} ℤ) where
  obj P := projectivePresentationTargetRowFunctor P.unop
  map f := projectivePresentationTargetRowMap f.unop.hom
  map_id P := by
    apply NatTrans.ext
    funext B
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    exact projectivePresentationQuotientRowMap_id B.hom P.unop.shortExact
  map_comp {P Q T} f g := by
    apply NatTrans.ext
    funext B
    letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    letI : Projective T.unop.sequence.X₂ := T.unop.middleProjective
    exact projectivePresentationQuotientRowMap_comp B.hom T.unop.shortExact
      Q.unop.shortExact P.unop.shortExact g.unop.hom f.unop.hom

/-- Every original quotient/target pair gives an exact Hom row of the bifunctor. -/
theorem projectivePresentationHomRowBifunctor_exact
    (P : (ProjectiveQuotientPresentationCategory D)ᵒᵖ) (B : Arrow D) :
    (((projectivePresentationHomRowBifunctor (D := D)).obj P).obj B).Exact := by
  letI : Projective P.unop.sequence.X₂ := P.unop.middleProjective
  exact P.unop.sequence.presentationLiftObstructionRow_exact B.hom P.unop.shortExact

/-- The original target component is retained by every morphism of the inner functor. -/
theorem projectivePresentationHomRowBifunctor_target_f
    (P : (ProjectiveQuotientPresentationCategory D)ᵒᵖ) {B B' : Arrow D} (a : B ⟶ B') :
    ((((projectivePresentationHomRowBifunctor (D := D)).obj P).map a).τ₁).hom =
      Linear.rightComp ℤ P.unop.sequence.X₃ a.left := rfl

/-- The original quotient precomposition is retained by the outer natural transformation. -/
theorem projectivePresentationHomRowBifunctor_quotient_f
    {P Q : (ProjectiveQuotientPresentationCategory D)ᵒᵖ} (q : P ⟶ Q) (B : Arrow D) :
    (((projectivePresentationHomRowBifunctor (D := D)).map q).app B).τ₁.hom =
      Linear.leftComp ℤ B.left q.unop.hom := rfl

end CategoryTheory.ShortComplex
