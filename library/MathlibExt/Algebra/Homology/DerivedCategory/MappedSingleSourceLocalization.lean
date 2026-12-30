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

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Localization of the mapped single family

The mapped bounded-below homotopy family, embedded in the derived category, is
isomorphic as a single family to the mapped cochain family followed by
localization. The isomorphism uses the quotient comparison and retains
the shift compatibilities in all degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wD

namespace CategoryTheory.Functor.MappedSingleSourceChartShift

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original bounded-below mapped-single family and the cochain mapped-single
family agree after localization, including their single-family shift maps. -/
def mappedSingleFamilyLocalizationIso :
    (((HomotopyCategory.Plus.singleFunctors C).postcomp
      (F.mapHomotopyCategoryPlus ⋙ (DerivedCategory.Plus.Qh (C := D)))).postcomp
        (DerivedCategory.Plus.ι (C := D))) ≅
      (((CochainComplex.singleFunctors C).postcomp
        (F.mapHomologicalComplex (.up ℤ))).postcomp (DerivedCategory.Q (C := D))) := by
  let S := HomotopyCategory.Plus.singleFunctors C
  let T := CochainComplex.singleFunctors C
  let J := HomotopyCategory.Plus.ι C
  let I := DerivedCategory.Plus.ι (C := D)
  let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let Fh := F.mapHomotopyCategory (.up ℤ)
  let Qh := DerivedCategory.Qh (C := D)
  let R := Fh ⋙ Qh
  let Qc := HomotopyCategory.quotient C (.up ℤ)
  let Qd := HomotopyCategory.quotient D (.up ℤ)
  let Fc := F.mapHomologicalComplex (.up ℤ)
  let Q := DerivedCategory.Q (C := D)
  let eP : P ⋙ I ≅ J ⋙ R :=
    Functor.associator F.mapHomotopyCategoryPlus DerivedCategory.Plus.Qh I ≪≫
      Functor.isoWhiskerLeft F.mapHomotopyCategoryPlus
        (DerivedCategory.Plus.QhCompιIsoιCompQh D) ≪≫
      (Functor.associator F.mapHomotopyCategoryPlus (HomotopyCategory.Plus.ι D) Qh).symm ≪≫
      Functor.isoWhiskerRight F.mapHomotopyCategoryPlusCompι Qh ≪≫
      Functor.associator J Fh Qh
  letI : NatTrans.CommShift eP.hom ℤ := by
    dsimp only [eP, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  let eS : S.postcomp J ≅ HomotopyCategory.singleFunctors C :=
    SingleFunctors.liftPostcompIso (HomotopyCategory.singleFunctors C) J
      (HomotopyCategory.Plus.singleFunctor C) (HomotopyCategory.Plus.singleFunctorCompιIso C)
  let eR : Qc ⋙ R ≅ Fc ⋙ Q :=
    (Functor.associator Qc Fh Qh).symm ≪≫
      Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)) Qh ≪≫
      Functor.associator Fc Qd Qh ≪≫
      Functor.isoWhiskerLeft Fc (DerivedCategory.quotientCompQhIso D)
  letI : NatTrans.CommShift eR.hom ℤ := by
    dsimp only [eR, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  exact SingleFunctors.postcompPostcompIso S P I ≪≫
    SingleFunctors.postcompIsoOfIso S eP ≪≫
    (SingleFunctors.postcompPostcompIso S J R).symm ≪≫
    (SingleFunctors.postcompFunctor C ℤ R).mapIso
      (eS ≪≫ HomotopyCategory.singleFunctorsPostcompQuotientIso C) ≪≫
    SingleFunctors.postcompPostcompIso T Qc R ≪≫
    SingleFunctors.postcompIsoOfIso T eR ≪≫
    (SingleFunctors.postcompPostcompIso T Fc Q).symm

end CategoryTheory.Functor.MappedSingleSourceChartShift
