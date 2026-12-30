/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Total right-derived units on cochain complexes

The homotopy-category derived unit transports to the cochain-to-derived
localization square. Its component at a K-injective complex is invertible.
Naturality computes maps into such a complex, with arbitrary cochain sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

set_option quotPrecheck false in
local notation "FH" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
set_option quotPrecheck false in
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "RF" => (FH).totalRightDerived DerivedCategory.Qh W
set_option quotPrecheck false in
local notation "uF" => (FH).totalRightDerivedUnit DerivedCategory.Qh W

/-- The total right-derived unit on cochain complexes, expressed through the
cochain localization and the induced homotopy functor. -/
def totalRightDerivedCochainUnit :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF := by
  let source : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ≅
      HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ FH :=
    isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso D).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _
  let target : HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ (DerivedCategory.Qh ⋙ RF) ≅
      DerivedCategory.Q ⋙ RF :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (DerivedCategory.quotientCompQhIso C) RF
  exact source.hom ≫ whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ)) uF ≫ target.hom

/-- The cochain unit component retains both localization comparison maps. -/
lemma totalRightDerivedCochainUnit_app (K : CochainComplex C ℤ) :
    F.totalRightDerivedCochainUnit.app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
        (uF).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
        (RF).map ((DerivedCategory.quotientCompQhIso C).hom.app K) := by
  simp only [totalRightDerivedCochainUnit, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Category.assoc, NatTrans.id_app, Functor.map_id, Iso.symm_hom]

/-- The cochain unit is natural for maps between complexes with arbitrary tails. -/
@[reassoc]
lemma totalRightDerivedCochainUnit_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        F.totalRightDerivedCochainUnit.app L =
      F.totalRightDerivedCochainUnit.app K ≫ (RF).map (DerivedCategory.Q.map f) :=
  F.totalRightDerivedCochainUnit.naturality f

/-- The total cochain unit is invertible at every K-injective complex. -/
instance isIso_totalRightDerivedCochainUnit_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (F.totalRightDerivedCochainUnit.app I) := by
  letI : IsIso ((uF).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) :=
    isIso_rightDerivedUnit_app_of_isKInjective FH DerivedCategory.Qh RF uF I
  rw [F.totalRightDerivedCochainUnit_app]
  infer_instance

/-- A map into a K-injective complex is read by the inverse of its derived unit. -/
@[reassoc]
lemma totalRightDerivedCochainUnit_map_to_kInjective
    {K I : CochainComplex C ℤ} (q : K ⟶ I) [I.IsKInjective] :
    F.totalRightDerivedCochainUnit.app K ≫ (RF).map (DerivedCategory.Q.map q) ≫
        CategoryTheory.inv (F.totalRightDerivedCochainUnit.app I) =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  rw [← F.totalRightDerivedCochainUnit_naturality_assoc]
  simp

end CategoryTheory.Functor
