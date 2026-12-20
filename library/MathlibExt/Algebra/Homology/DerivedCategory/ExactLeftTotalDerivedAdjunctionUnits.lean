/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactLeftTotalDerivedAdjunction

/-!
# Cochain units and counits of the total-derived adjunction

The total-derived unit and counit are computed from the cochain
adjunction through the homotopy and derived localization charts. The formulas
apply to arbitrary integer-indexed complexes and retain both cochain maps.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe uC uD vC vD wC wD wGD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  [IsGrothendieckAbelian.{wGD} D]
  {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The total-derived unit recovers the cochain unit after its two charts.

The middle map is the cochain unit localized to homotopy, with the two
prolongation charts. Composing the derived unit with the exact-left factor chart
agrees with that map followed by the total-right-derived unit.
-/
@[reassoc]
theorem Adjunction.totalRightDerivedOfExactLeft_unit_cochain
    (h : L ⊣ G) (K : CochainComplex C ℤ) :
    let c := ComplexShape.up ℤ
    let Q₀C := HomotopyCategory.quotient C c
    let QC := DerivedCategory.Qh (C := C)
    let QD := DerivedCategory.Qh (C := D)
    let WD := HomotopyCategory.quasiIso D c
    let FG := G.mapHomotopyCategory c ⋙ QC
    let RG := FG.totalRightDerived QD WD
    (h.totalRightDerivedOfExactLeft).unit.app (QC.obj (Q₀C.obj K)) ≫
      RG.map (L.mapDerivedCategoryFactorsh.hom.app (Q₀C.obj K)) =
    QC.map (Q₀C.map (h.mapCochainComplex.unit.app K) ≫
      (G.mapHomotopyCategoryFactors c).inv.app ((L.mapHomologicalComplex c).obj K) ≫
        (G.mapHomotopyCategory c).map ((L.mapHomotopyCategoryFactors c).inv.app K)) ≫
          (FG.totalRightDerivedUnit QD WD).app ((L.mapHomotopyCategory c).obj (Q₀C.obj K)) := by
  let c := ComplexShape.up ℤ
  let Q₀C := HomotopyCategory.quotient C c
  let Q₀D := HomotopyCategory.quotient D c
  let H₀C := HomologicalComplex.homotopyEquivalences C c
  let H₀D := HomologicalComplex.homotopyEquivalences D c
  let Lh := L.mapHomotopyCategory c
  let Gh := G.mapHomotopyCategory c
  letI : CatCommSq (L.mapHomologicalComplex c) Q₀C Q₀D Lh :=
    ⟨(L.mapHomotopyCategoryFactors c).symm⟩
  letI : CatCommSq (G.mapHomologicalComplex c) Q₀D Q₀C Gh :=
    ⟨(G.mapHomotopyCategoryFactors c).symm⟩
  let ah : Lh ⊣ Gh :=
    h.mapCochainComplex.localization Q₀C H₀C Q₀D H₀D Lh Gh
  let QC := DerivedCategory.Qh (C := C)
  let QD := DerivedCategory.Qh (C := D)
  let WC := HomotopyCategory.quasiIso C c
  let WD := HomotopyCategory.quasiIso D c
  let LF := L.mapDerivedCategory
  let FG := Gh ⋙ QC
  let RG := FG.totalRightDerived QD WD
  let α := L.mapDerivedCategoryFactorsh.hom
  let β := FG.totalRightDerivedUnit QD WD
  letI : LF.IsLeftDerivedFunctor α WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC LF L.mapDerivedCategoryFactorsh
  letI : RG.IsRightDerivedFunctor β WD := by
    dsimp only [RG, β]
    infer_instance
  letI : (LF ⋙ RG).IsLeftDerivedFunctor
      ((Functor.associator QC LF RG).inv ≫ Functor.whiskerRight α RG) WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC (LF ⋙ RG)
      ((Functor.associator QC LF RG).symm ≪≫
        isoWhiskerRight L.mapDerivedCategoryFactorsh RG)
  letI : (RG ⋙ LF).IsRightDerivedFunctor
      (Functor.whiskerRight β LF ≫ (Functor.associator QD RG LF).hom) WD :=
    Functor.isRightDerivedFunctor_postcompose_of_kInjective_models FG RG β LF
  change (ah.derivedη WC α β).app (QC.obj (Q₀C.obj K)) ≫
      RG.map (α.app (Q₀C.obj K)) = _
  rw [ah.derivedη_fac_app WC α β]
  simpa only [Category.assoc] using congrArg
    (fun f => QC.map f ≫ β.app (Lh.obj (Q₀C.obj K)))
    (h.mapCochainComplex.localization_unit_app Q₀C H₀C Q₀D H₀D Lh Gh K)

/-- The total-derived counit recovers the cochain counit after its two charts.

The exact-left image of the total-right-derived unit, followed by the counit,
identifies with the left factor chart and the localized cochain counit.
-/
@[reassoc]
theorem Adjunction.totalRightDerivedOfExactLeft_counit_cochain
    (h : L ⊣ G) (K : CochainComplex D ℤ) :
    let c := ComplexShape.up ℤ
    let Q₀D := HomotopyCategory.quotient D c
    let QC := DerivedCategory.Qh (C := C)
    let QD := DerivedCategory.Qh (C := D)
    let WD := HomotopyCategory.quasiIso D c
    let FG := G.mapHomotopyCategory c ⋙ QC
    L.mapDerivedCategory.map ((FG.totalRightDerivedUnit QD WD).app (Q₀D.obj K)) ≫
      (h.totalRightDerivedOfExactLeft).counit.app (QD.obj (Q₀D.obj K)) =
    L.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory c).obj (Q₀D.obj K)) ≫
      QD.map ((L.mapHomotopyCategory c).map ((G.mapHomotopyCategoryFactors c).hom.app K) ≫
        (L.mapHomotopyCategoryFactors c).hom.app ((G.mapHomologicalComplex c).obj K) ≫
          Q₀D.map (h.mapCochainComplex.counit.app K)) := by
  let c := ComplexShape.up ℤ
  let Q₀C := HomotopyCategory.quotient C c
  let Q₀D := HomotopyCategory.quotient D c
  let H₀C := HomologicalComplex.homotopyEquivalences C c
  let H₀D := HomologicalComplex.homotopyEquivalences D c
  let Lh := L.mapHomotopyCategory c
  let Gh := G.mapHomotopyCategory c
  letI : CatCommSq (L.mapHomologicalComplex c) Q₀C Q₀D Lh :=
    ⟨(L.mapHomotopyCategoryFactors c).symm⟩
  letI : CatCommSq (G.mapHomologicalComplex c) Q₀D Q₀C Gh :=
    ⟨(G.mapHomotopyCategoryFactors c).symm⟩
  let ah : Lh ⊣ Gh :=
    h.mapCochainComplex.localization Q₀C H₀C Q₀D H₀D Lh Gh
  let QC := DerivedCategory.Qh (C := C)
  let QD := DerivedCategory.Qh (C := D)
  let WC := HomotopyCategory.quasiIso C c
  let WD := HomotopyCategory.quasiIso D c
  let LF := L.mapDerivedCategory
  let FG := Gh ⋙ QC
  let RG := FG.totalRightDerived QD WD
  let α := L.mapDerivedCategoryFactorsh.hom
  let β := FG.totalRightDerivedUnit QD WD
  letI : LF.IsLeftDerivedFunctor α WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC LF L.mapDerivedCategoryFactorsh
  letI : RG.IsRightDerivedFunctor β WD := by
    dsimp only [RG, β]
    infer_instance
  letI : (LF ⋙ RG).IsLeftDerivedFunctor
      ((Functor.associator QC LF RG).inv ≫ Functor.whiskerRight α RG) WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC (LF ⋙ RG)
      ((Functor.associator QC LF RG).symm ≪≫
        isoWhiskerRight L.mapDerivedCategoryFactorsh RG)
  letI : (RG ⋙ LF).IsRightDerivedFunctor
      (Functor.whiskerRight β LF ≫ (Functor.associator QD RG LF).hom) WD :=
    Functor.isRightDerivedFunctor_postcompose_of_kInjective_models FG RG β LF
  change LF.map (β.app (Q₀D.obj K)) ≫
      (ah.derivedε WD α β).app (QD.obj (Q₀D.obj K)) = _
  rw [ah.derivedε_fac_app WD α β]
  simpa only [Category.assoc] using congrArg
    (fun f => α.app (Gh.obj (Q₀D.obj K)) ≫ QD.map f)
    (h.mapCochainComplex.localization_counit_app Q₀C H₀C Q₀D H₀D Lh Gh K)

end CategoryTheory
