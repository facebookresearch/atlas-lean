/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Transformations

/-!
# The additive all-shape cofiber functor

Binary biproducts in the source category give a cofiber for every arrow.
The component square map defines its additive functor. An additive
coefficient functor gives a second functor on the same source arrows;
only image biproducts are needed in its target category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable (C : Type uC) [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
variable {ι : Type w} (c : ComplexShape ι) [DecidableRel c.Rel]

/-- The native cofiber objects and all-shape square maps form a functor. -/
def functor : Arrow (HomologicalComplex C c) ⥤ HomologicalComplex C c where
  obj a := homotopyCofiber a.hom
  map a := mapSquare _ _ a
  map_id a := mapSquare_id a.hom
  map_comp a b := mapSquare_comp _ _ _ a b

/-- The cofiber functor is additive on the original arrow morphisms. -/
instance functor_additive : (functor C c).Additive where
  map_add {X Y f g} := mapSquare_add _ _ f g

variable {D : Type uD} [Category.{vD} D] [Preadditive D]

attribute [local instance] mappedCofiberData

/-- Native cofibers of the coefficient arrows form a functor on the source arrows. -/
def afterFunctor (H : C ⥤ D) [H.Additive] :
    Arrow (HomologicalComplex C c) ⥤ HomologicalComplex D c where
  obj a := mappedCofiber H a.hom
  map a := mappedSquare H _ _ a
  map_id a := mappedSquare_id H a.hom
  map_comp a b := mappedSquare_comp H _ _ _ a b

/-- The coefficient-arrow functor is additive without global target biproducts. -/
instance afterFunctor_additive (H : C ⥤ D) [H.Additive] : (afterFunctor C c H).Additive where
  map_add {X Y f g} := mappedSquare_add H _ _ f g

/-- The native object charts give the natural coefficient comparison of cofiber functors. -/
def coefficientNatIso (H : C ⥤ D) [H.Additive] :
    functor C c ⋙ H.mapHomologicalComplex c ≅ afterFunctor C c H :=
  NatIso.ofComponents (fun a => coefficientIso H a.hom)
    (fun a => coefficient_naturality H _ _ a)

/-- The coefficient natural isomorphism has the original native object component. -/
@[simp] theorem coefficientNatIso_hom_app (H : C ⥤ D) [H.Additive]
    (a : Arrow (HomologicalComplex C c)) :
    (coefficientNatIso C c H).hom.app a = (coefficientIso H a.hom).hom := rfl

/-- The inverse natural comparison has the corresponding native inverse component. -/
@[simp] theorem coefficientNatIso_inv_app (H : C ⥤ D) [H.Additive]
    (a : Arrow (HomologicalComplex C c)) :
    (coefficientNatIso C c H).inv.app a = (coefficientIso H a.hom).inv := rfl

variable {H J U : C ⥤ D} [H.Additive] [J.Additive] [U.Additive]

/-- A coefficient transformation gives a natural transformation of image cofiber functors. -/
def transformation (σ : H ⟶ J) : afterFunctor C c H ⟶ afterFunctor C c J where
  app a := transformationMap σ a.hom
  naturality a b f := transformationMap_naturality σ _ _ f

/-- The family transformation retains its original component square map. -/
@[simp] theorem transformation_app (σ : H ⟶ J) (a : Arrow (HomologicalComplex C c)) :
    (transformation C c σ).app a = transformationMap σ a.hom := rfl

/-- Identity coefficient transformations give identity family transformations. -/
@[simp] theorem transformation_id : transformation C c (𝟙 H) = 𝟙 (afterFunctor C c H) := by
  apply NatTrans.ext
  intro a
  exact transformationMap_id (φ := a.hom)

/-- Composition of coefficient transformations is retained on the whole family. -/
@[reassoc] theorem transformation_comp (σ : H ⟶ J) (τ : J ⟶ U) :
    transformation C c (σ ≫ τ) = transformation C c σ ≫ transformation C c τ := by
  apply NatTrans.ext
  intro a
  exact transformationMap_comp σ a.hom τ

/-- The natural comparison is compatible with every coefficient transformation. -/
@[reassoc] theorem coefficientNatIso_transformation (σ : H ⟶ J) :
    whiskerLeft (functor C c) (NatTrans.mapHomologicalComplex σ c) ≫
        (coefficientNatIso C c J).hom =
      (coefficientNatIso C c H).hom ≫ transformation C c σ := by
  apply NatTrans.ext
  intro a
  exact coefficient_transformation σ a.hom

/-- The inverse family charts have the same coefficient-transformation characteristic. -/
@[reassoc] theorem coefficientNatIso_inv_transformation (σ : H ⟶ J) :
    transformation C c σ ≫ (coefficientNatIso C c J).inv =
      (coefficientNatIso C c H).inv ≫
        whiskerLeft (functor C c) (NatTrans.mapHomologicalComplex σ c) := by
  apply NatTrans.ext
  intro a
  exact coefficient_transformation_inv σ a.hom

/-- Addition of coefficient transformations is retained on the whole cofiber family. -/
@[reassoc] theorem transformation_add (σ τ : H ⟶ J) :
    transformation C c (σ + τ) = transformation C c σ + transformation C c τ := by
  apply NatTrans.ext
  intro a
  exact transformationMap_add σ a.hom τ

/-- The zero coefficient transformation is zero on the entire family. -/
@[simp] theorem transformation_zero :
    transformation C c (0 : H ⟶ J) = 0 := by
  apply NatTrans.ext
  intro a
  exact transformationMap_zero (H := H) (J := J) a.hom

/-- The family-level coefficient-transformation assignment is additive. -/
def transformationAddHom :
    (H ⟶ J) →+ (afterFunctor C c H ⟶ afterFunctor C c J) where
  toFun σ := transformation C c σ
  map_zero' := transformation_zero C c
  map_add' σ τ := transformation_add C c σ τ

/-- Integer multiples of coefficient transformations are retained by the whole family. -/
@[reassoc] theorem transformation_zsmul (n : ℤ) (σ : H ⟶ J) :
    transformation C c (n • σ) = n • transformation C c σ := by
  exact map_zsmul (transformationAddHom C c (H := H) (J := J)) _ _

end HomologicalComplex.CofiberSquare
