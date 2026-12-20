/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientUnit

/-!
# Coefficient transformations and changes of injective resolution

A morphism lifted between two chosen injective resolutions computes an ordinary
right-derived map. Applying a coefficient transformation before or after that
lift gives the same cochain map on homology. The computing charts identify both
paths with the original coefficient-natural ordinary derived transformation.

The resolution lift is supplied with its augmentation square; no comparison
between the desired homology maps is an input.
-/

@[expose] public noncomputable section

namespace CategoryTheory.InjectiveResolution

open Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Coefficients commute with the actual cochain lift between computing models. -/
@[reassoc]
theorem coefficient_lift_square
    {X Y : C} (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫
        (α.mapHomologicalComplex (ComplexShape.up ℕ)).app Q.cocomplex =
      (α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ :=
  (α.mapHomologicalComplex (ComplexShape.up ℕ)).naturality φ

/-- The two coefficient/lift paths have equal homology maps in every degree. -/
@[reassoc]
theorem coefficient_lift_homology_square
    {X Y : C} (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G) (n : ℕ) :
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app Q.cocomplex) =
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex) ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  exact (H.map_comp _ _).symm.trans
    ((congrArg (fun f => H.map f) (coefficient_lift_square P Q φ α)).trans
      (H.map_comp _ _))

variable [HasInjectiveResolutions C]

/-- A coefficient-natural ordinary derived map is computed by the coefficient
map on the source resolution followed by the original resolution lift. -/
@[reassoc]
theorem rightDerived_map_coefficient_comp_model_hom
    {X Y : C} (f : X ⟶ Y) (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0)
    (α : F ⟶ G) (n : ℕ) :
    (F.rightDerived n).map f ≫ (α.rightDerived n).app Y ≫
        (Q.isoRightDerivedObj G n).hom =
      (P.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex ≫
            (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  let aP := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex
  let aQ := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app Q.cocomplex
  let fF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let fG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hα : (α.rightDerived n).app Y ≫ (Q.isoRightDerivedObj G n).hom =
      (Q.isoRightDerivedObj F n).hom ≫ H.map aQ :=
    Q.rightDerived_coefficient_comp_model_hom α n
  have hφ : (F.rightDerived n).map f ≫ (Q.isoRightDerivedObj F n).hom =
      (P.isoRightDerivedObj F n).hom ≫ H.map fF :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f P Q φ comm F n
  have hsquare : fF ≫ aQ = aP ≫ fG := coefficient_lift_square P Q φ α
  calc
    (F.rightDerived n).map f ≫ (α.rightDerived n).app Y ≫
        (Q.isoRightDerivedObj G n).hom =
        (F.rightDerived n).map f ≫ ((Q.isoRightDerivedObj F n).hom ≫ H.map aQ) :=
      congrArg (fun g => (F.rightDerived n).map f ≫ g) hα
    _ = ((F.rightDerived n).map f ≫ (Q.isoRightDerivedObj F n).hom) ≫ H.map aQ :=
      (Category.assoc _ _ _).symm
    _ = ((P.isoRightDerivedObj F n).hom ≫ H.map fF) ≫ H.map aQ :=
      congrArg (fun g => g ≫ H.map aQ) hφ
    _ = (P.isoRightDerivedObj F n).hom ≫ (H.map fF ≫ H.map aQ) :=
      Category.assoc _ _ _
    _ = (P.isoRightDerivedObj F n).hom ≫ H.map (fF ≫ aQ) :=
      congrArg (fun g => (P.isoRightDerivedObj F n).hom ≫ g) (H.map_comp _ _).symm
    _ = (P.isoRightDerivedObj F n).hom ≫ H.map (aP ≫ fG) :=
      congrArg (fun g => (P.isoRightDerivedObj F n).hom ≫ H.map g) hsquare

/-- Reversing the two ordinary derived maps gives the same computing expression. -/
@[reassoc]
theorem rightDerived_coefficient_map_comp_model_hom
    {X Y : C} (f : X ⟶ Y) (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0)
    (α : F ⟶ G) (n : ℕ) :
    (α.rightDerived n).app X ≫ (G.rightDerived n).map f ≫
        (Q.isoRightDerivedObj G n).hom =
      (P.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex ≫
            (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) := by
  calc
    _ = ((α.rightDerived n).app X ≫ (G.rightDerived n).map f) ≫
        (Q.isoRightDerivedObj G n).hom := (Category.assoc _ _ _).symm
    _ = ((F.rightDerived n).map f ≫ (α.rightDerived n).app Y) ≫
        (Q.isoRightDerivedObj G n).hom :=
      congrArg (fun g => g ≫ (Q.isoRightDerivedObj G n).hom) ((α.rightDerived n).naturality f).symm
    _ = (F.rightDerived n).map f ≫ (α.rightDerived n).app Y ≫
        (Q.isoRightDerivedObj G n).hom := Category.assoc _ _ _
    _ = _ := rightDerived_map_coefficient_comp_model_hom f P Q φ comm α n

end CategoryTheory.InjectiveResolution
