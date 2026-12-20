/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Homology/DerivedIndexing/Basic.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.MappedSingleCochainCoefficientShift
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Shift calibration of mapped-single source charts

The source chart is the composite of the mapped-single comparison, the
homotopy-to-derived single comparison and the single-object homology chart.
Its inverse is compatible with the single-family shift to degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD wD

namespace CategoryTheory.Functor.MappedSingleSourceChartShift

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

private def singleQhIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor D n ≅
      HomotopyCategory.Plus.singleFunctor D n ⋙ DerivedCategory.Plus.Qh :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedCategory.singleFunctorIsoCompQh D n)

private def mapHomotopySingleIso (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ F.mapHomotopyCategory (.up ℤ) ≅
      F ⋙ HomotopyCategory.singleFunctor D n :=
  isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D n).symm

private def mapHomotopyPlusSingleIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
    (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
        F.mapHomotopyCategoryPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n)
        (F.mapHomotopyCategory (.up ℤ)) ≪≫
      mapHomotopySingleIso F n ≪≫
      isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D n).symm ≪≫
      (Functor.associator _ _ _).symm)

private def mapSingleQhIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ≅ F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomotopyPlusSingleIso F n) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft F (singleQhIso (D := D) n).symm

private def sourceIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D n ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapSingleQhIso F n) (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n) ≪≫
    F.rightUnitor

private def degreeChart (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D 0).shift n ≅
      DerivedCategory.Plus.homologyFunctor D n :=
  eqToIso (by
    change DerivedCategory.Plus.ι ⋙ (DerivedCategory.homologyFunctor D 0).shift n =
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n
    rw [DerivedCategory.shift_homologyFunctor])

private lemma sourceIso_shift_coefficient (M : C) (n : ℤ) :
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let H := DerivedCategory.Plus.homologyFunctor D 0
    let a := fun m : ℤ => (sourceIso F m).inv.app M ≫
      (degreeChart (D := D) m).inv.app (P.obj ((S.functor m).obj M))
    let κ := fun m : ℤ =>
      (H.shift m).map (((S.postcomp P).shiftIso (-m) m 0 (by omega)).inv.app M) ≫
        (H.shiftIso (-m) m 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj M)
    a n ≫ κ n = a 0 ≫ κ 0 := by
  let S := HomotopyCategory.Plus.singleFunctors C
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let H := DerivedCategory.Plus.homologyFunctor D 0
  have hc := F.mapped_single_homology_shift_coefficient M n
  dsimp only at hc
  let B₀ := (HomologicalComplex.homologyFunctor D (.up ℤ) 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app M) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj M)
  have hc₀ := congrArg (fun k => k ≫ B₀.hom) hc
  apply (cancel_mono ((degreeChart (D := D) 0).hom.app (P.obj ((S.functor 0).obj M)) ≫
    (sourceIso F 0).hom.app M)).1
  simpa [S, P, H, sourceIso, mapSingleQhIso, mapHomotopyPlusSingleIso,
    mapHomotopySingleIso, singleQhIso, degreeChart, B₀,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.fullyFaithfulCancelRight_inv_app,
    HomotopyCategory.Plus.singleFunctor, HomotopyCategory.Plus.singleFunctors,
    HomotopyCategory.Plus.singleFunctorCompιIso, Functor.mapHomotopyCategoryPlusCompι,
    SingleFunctors.postcomp, SingleFunctors.lift, SingleFunctors.lift.shiftIso,
    Functor.ShiftSequence.leftComp, Functor.ShiftSequence.induced,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorIsoCompQh, DerivedCategory.singleFunctorsPostcompQhIso,
    DerivedCategory.singleFunctorsPostcompQIso, HomotopyCategory.singleFunctorPostcompQuotientIso,
    HomotopyCategory.singleFunctorsPostcompQuotientIso, Functor.mapHomotopyCategoryFactors,
    DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj,
    DerivedCategory.homologyFunctorFactorsh_inv_app_quotient_obj,
    DerivedCategory.homologyFunctorFactors_hom_naturality, Functor.shiftMap,
    Functor.map_comp, Category.assoc] using hc₀

/-- The inverse mapped-single source chart followed by the single-family shift
to degree zero is independent of the supporting degree. All comparison maps are
the displayed mapped-single and homology constructors. -/
lemma coefficient_shift_calibration (M : C) (n : ℤ) :
    let singleQh := fun m : ℤ =>
      Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
        (DerivedCategory.singleFunctorIsoCompQh D m)
    let mapHomotopySingle := fun m : ℤ =>
      isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso C m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (F.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft F (HomotopyCategory.singleFunctorPostcompQuotientIso D m).symm
    let mapHomotopyPlusSingle := fun m : ℤ =>
      Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
        (Functor.associator _ _ _ ≪≫
          isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C m)
            F.mapHomotopyCategoryPlusCompι ≪≫
          (Functor.associator _ _ _).symm ≪≫
          isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C m)
            (F.mapHomotopyCategory (.up ℤ)) ≪≫
          mapHomotopySingle m ≪≫
          isoWhiskerLeft F (HomotopyCategory.Plus.singleFunctorCompιIso D m).symm ≪≫
          (Functor.associator _ _ _).symm)
    let mapSingleQh := fun m : ℤ =>
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (mapHomotopyPlusSingle m) DerivedCategory.Plus.Qh ≪≫
        Functor.associator _ _ _ ≪≫ isoWhiskerLeft F (singleQh m).symm
    let source := fun m : ℤ =>
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (mapSingleQh m) (DerivedCategory.Plus.homologyFunctor D m) ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft F
          (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) m) ≪≫
        F.rightUnitor
    let degree := fun m : ℤ => eqToIso (by
      change DerivedCategory.Plus.ι ⋙ (DerivedCategory.homologyFunctor D 0).shift m =
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D m
      rw [DerivedCategory.shift_homologyFunctor])
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let H := DerivedCategory.Plus.homologyFunctor D 0
    let a := fun m : ℤ => (source m).inv.app M ≫
      (degree m).inv.app (P.obj ((S.functor m).obj M))
    let κ := fun m : ℤ =>
      (H.shift m).map (((S.postcomp P).shiftIso (-m) m 0 (by omega)).inv.app M) ≫
        (H.shiftIso (-m) m 0 (by omega)).hom.app (((S.postcomp P).functor 0).obj M)
    a n ≫ κ n = a 0 ≫ κ 0 := by
  exact sourceIso_shift_coefficient F M n

end CategoryTheory.Functor.MappedSingleSourceChartShift
