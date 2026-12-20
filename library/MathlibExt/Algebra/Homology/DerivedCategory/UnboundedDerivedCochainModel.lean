/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTermwiseInjectiveModel

/-!
# Natural cochain unit and unbounded functorial injective-model comparison

The cochain unit comes from the total-derived unit and the quotient comparisons.
A functorial K-injective resolution with its quasi-isomorphic inclusion identifies
the total-derived object with the localization of its termwise resolution image.
These identifications are natural in the input integer-indexed cochain complex.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The canonical total-derived cochain unit is obtained from the homotopy
unit by the quotient and coefficient-functor factorization maps. -/
def totalRightDerivedCochainUnit :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RF :=
  (Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
    (DerivedCategory.quotientCompQhIso D).symm).hom ≫
  (Functor.associator _ _ _).inv ≫
  (Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm
    DerivedCategory.Qh).hom ≫
  (Functor.associator _ _ _).hom ≫
  whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))) ≫
  (Functor.associator _ _ _).inv ≫
  (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso C) RF).hom

/-- The component formula retains the quotient maps and total unit. -/
theorem totalRightDerivedCochainUnit_app (K : CochainComplex C ℤ) :
    F.totalRightDerivedCochainUnit.app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
      RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K) := by
  simp only [totalRightDerivedCochainUnit, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, Iso.symm_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.assoc,
    Category.id_comp, Category.comp_id]

/-- K-injectivity earns invertibility of the cochain unit component. -/
theorem isIso_totalRightDerivedCochainUnit_of_isKInjective
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (F.totalRightDerivedCochainUnit.app I) := by
  let H := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let α := H.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  letI := H.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  letI := H.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α I
  rw [F.totalRightDerivedCochainUnit_app]
  infer_instance

/-- The chosen functorial resolution constructs a natural unbounded model
comparison, using its inclusion and the cochain derived unit. -/
def totalRightDerivedFunctorialModelIso :
    DerivedCategory.Q ⋙ RF ≅ CochainComplex.kInjectiveResolutionFunctor C ⋙
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := by
  let J := CochainComplex.kInjectiveResolutionFunctor C
  let q := CochainComplex.kInjectiveResolutionInclusion C
  let a : DerivedCategory.Q ⋙ RF ⟶ J ⋙ DerivedCategory.Q ⋙ RF :=
    (Functor.leftUnitor _).inv ≫ whiskerRight q (DerivedCategory.Q ⋙ RF)
  let b : J ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      J ⋙ DerivedCategory.Q ⋙ RF := whiskerLeft J F.totalRightDerivedCochainUnit
  letI ha (K : CochainComplex C ℤ) : IsIso (a.app K) := by
    dsimp [a, q]
    infer_instance
  letI hb (K : CochainComplex C ℤ) : IsIso (b.app K) := by
    dsimp [b, J]
    exact F.isIso_totalRightDerivedCochainUnit_of_isKInjective _
  letI : IsIso a := NatIso.isIso_of_isIso_app a
  letI : IsIso b := NatIso.isIso_of_isIso_app b
  exact asIso a ≪≫ (asIso b).symm

/-- The unbounded model comparison commutes with the cochain map
and the termwise image of its functorial resolution map. -/
theorem totalRightDerivedFunctorialModelIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    RF.map (DerivedCategory.Q.map f) ≫ F.totalRightDerivedFunctorialModelIso.hom.app L =
      F.totalRightDerivedFunctorialModelIso.hom.app K ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((CochainComplex.kInjectiveResolutionFunctor C).map f)) := by
  simpa only [Functor.comp_map] using F.totalRightDerivedFunctorialModelIso.hom.naturality f

end CategoryTheory.Functor
