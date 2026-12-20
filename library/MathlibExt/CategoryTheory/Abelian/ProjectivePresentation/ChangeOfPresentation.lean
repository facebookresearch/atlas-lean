/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.DefectFunctor

/-!
# Actual independence of the coefficient defect functor from the presentation family

Two native presentation families admit actual lifts of each identity object
map. Their coefficient defect maps are inverses because their composites
have the same base as the identity row map. The same lift-independence
argument proves naturality in arbitrary original object maps. The resulting
natural isomorphism is constructed; no model-agreement premise is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P Q : ∀ X : C, ProjectivePresentation X) (F : C ⥤ D) [F.Additive]

/-- The actual two identity-base presentation lifts give an isomorphism of native defects. -/
def coefficientDefectChangeComponent (X : C) :
    (coefficientDefectFunctor P F).obj X ≅ (coefficientDefectFunctor Q F).obj X where
  hom := leftDefectMap F (presentationRowMap (P X) (Q X) (𝟙 X))
  inv := leftDefectMap F (presentationRowMap (Q X) (P X) (𝟙 X))
  hom_inv_id := by
    rw [← leftDefectMap_comp]
    calc
      _ = leftDefectMap F (𝟙 (ShortComplex.kernelSequence (P X).f)) :=
        leftDefectMap_eq_of_base_eq
          (presentationRowMap (P X) (Q X) (𝟙 X) ≫ presentationRowMap (Q X) (P X) (𝟙 X))
          (𝟙 (ShortComplex.kernelSequence (P X).f)) (by simp) F
      _ = _ := leftDefectMap_id F
  inv_hom_id := by
    rw [← leftDefectMap_comp]
    calc
      _ = leftDefectMap F (𝟙 (ShortComplex.kernelSequence (Q X).f)) :=
        leftDefectMap_eq_of_base_eq
          (presentationRowMap (Q X) (P X) (𝟙 X) ≫ presentationRowMap (P X) (Q X) (𝟙 X))
          (𝟙 (ShortComplex.kernelSequence (Q X).f)) (by simp) F
      _ = _ := leftDefectMap_id F

/-- Actual object maps commute with the constructed presentation-change component. -/
@[reassoc]
lemma coefficientDefectChangeComponent_naturality {X Y : C} (f : X ⟶ Y) :
    (coefficientDefectFunctor P F).map f ≫ (coefficientDefectChangeComponent P Q F Y).hom =
      (coefficientDefectChangeComponent P Q F X).hom ≫ (coefficientDefectFunctor Q F).map f := by
  change leftDefectMap F (presentationRowMap (P X) (P Y) f) ≫
    leftDefectMap F (presentationRowMap (P Y) (Q Y) (𝟙 Y)) =
      leftDefectMap F (presentationRowMap (P X) (Q X) (𝟙 X)) ≫
        leftDefectMap F (presentationRowMap (Q X) (Q Y) f)
  rw [← leftDefectMap_comp, ← leftDefectMap_comp]
  exact leftDefectMap_eq_of_base_eq
    (presentationRowMap (P X) (P Y) f ≫ presentationRowMap (P Y) (Q Y) (𝟙 Y))
    (presentationRowMap (P X) (Q X) (𝟙 X) ≫ presentationRowMap (Q X) (Q Y) f)
    (by simp) F

/-- The actual presentation-change components form a natural isomorphism of defect functors. -/
def coefficientDefectChangePresentation :
    coefficientDefectFunctor P F ≅ coefficientDefectFunctor Q F :=
  NatIso.ofComponents (coefficientDefectChangeComponent P Q F)
    (fun f => coefficientDefectChangeComponent_naturality P Q F f)

/-- The change-of-presentation homomorphism is the actual identity-base defect map. -/
@[simp]
lemma coefficientDefectChangePresentation_hom_app (X : C) :
    (coefficientDefectChangePresentation P Q F).hom.app X =
      leftDefectMap F (presentationRowMap (P X) (Q X) (𝟙 X)) := rfl

/-- The inverse is the actual identity-base lift in the opposite direction. -/
@[simp]
lemma coefficientDefectChangePresentation_inv_app (X : C) :
    (coefficientDefectChangePresentation P Q F).inv.app X =
      leftDefectMap F (presentationRowMap (Q X) (P X) (𝟙 X)) := rfl

/-- Changing to the same presentation family acts identically on the actual defect functor. -/
@[simp]
lemma coefficientDefectChangePresentation_self :
    (coefficientDefectChangePresentation P P F).hom = 𝟙 (coefficientDefectFunctor P F) := by
  apply NatTrans.ext
  intro X
  change leftDefectMap F (presentationRowMap (P X) (P X) (𝟙 X)) = 𝟙 _
  exact leftDefectMap_identity_base P F X _ rfl

variable (T : ∀ X : C, ProjectivePresentation X)

/-- Actual presentation changes compose through their original identity-base row lifts. -/
lemma coefficientDefectChangePresentation_comp :
    (coefficientDefectChangePresentation P Q F).hom ≫
      (coefficientDefectChangePresentation Q T F).hom =
        (coefficientDefectChangePresentation P T F).hom := by
  apply NatTrans.ext
  intro X
  change leftDefectMap F (presentationRowMap (P X) (Q X) (𝟙 X)) ≫
    leftDefectMap F (presentationRowMap (Q X) (T X) (𝟙 X)) =
      leftDefectMap F (presentationRowMap (P X) (T X) (𝟙 X))
  rw [← leftDefectMap_comp]
  exact leftDefectMap_eq_of_base_eq
    (presentationRowMap (P X) (Q X) (𝟙 X) ≫ presentationRowMap (Q X) (T X) (𝟙 X))
    (presentationRowMap (P X) (T X) (𝟙 X)) (by simp) F

end CategoryTheory.ProjectivePresentation
