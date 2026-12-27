/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MappedSingleSourceLocalization

/-!
# Components of the mapped single localization comparison

In every degree, the localization family isomorphism evaluates to the
quotient comparison at the actual mapped cochain single complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wD

namespace CategoryTheory.Functor.MappedSingleSourceChartShift

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- Evaluation of the mapped-single localization comparison is the quotient
comparison at the original mapped cochain object. -/
lemma mappedSingleFamilyLocalizationIso_hom_app (M : C) (m : ℤ) :
    ((mappedSingleFamilyLocalizationIso F).hom.hom m).app M =
      (DerivedCategory.quotientCompQhIso D).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C m).obj M)) := by
  let S := HomotopyCategory.Plus.singleFunctors C
  let J := HomotopyCategory.Plus.ι C
  let Fh := F.mapHomotopyCategory (.up ℤ)
  let Qh := DerivedCategory.Qh (C := D)
  let Q := DerivedCategory.Q (C := D)
  let X := (HomotopyCategory.singleFunctor C m).obj M
  let Z := Qh.obj (Fh.obj X)
  let K := (F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C m).obj M)
  let W := Q.obj K
  let eS : S.postcomp J ≅ HomotopyCategory.singleFunctors C :=
    SingleFunctors.liftPostcompIso (HomotopyCategory.singleFunctors C) J
      (HomotopyCategory.Plus.singleFunctor C) (HomotopyCategory.Plus.singleFunctorCompιIso C)
  let e := eS ≪≫ HomotopyCategory.singleFunctorsPostcompQuotientIso C
  let v : Z ⟶ Z := Qh.map (Fh.map ((e.hom.hom m).app M))
  let q : Z ⟶ W := (DerivedCategory.quotientCompQhIso D).hom.app K
  have hId : ((e.hom.hom m).app M) = 𝟙 X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X
    exact Category.id_comp (𝟙 X)
  have hMap : v = 𝟙 Z :=
    (congrArg (fun f : X ⟶ X => Qh.map (Fh.map f)) hId).trans
      ((congrArg Qh.map (Fh.map_id X)).trans (Qh.map_id (Fh.obj X)))
  have hComposite :
      𝟙 Z ≫ (𝟙 Z ≫ 𝟙 Z) ≫ 𝟙 Z ≫ v ≫ 𝟙 Z ≫ (𝟙 Z ≫ q) ≫ 𝟙 W = q := by
    rw [hMap]
    simp only [Category.id_comp, Category.comp_id]
  simp only [mappedSingleFamilyLocalizationIso, Iso.trans_hom, Iso.symm_hom,
    SingleFunctors.comp_hom, SingleFunctors.postcompPostcompIso,
    SingleFunctors.postcompIsoOfIso, SingleFunctors.postcompFunctor,
    SingleFunctors.liftPostcompIso, SingleFunctors.isoMk, Functor.mapIso_hom,
    HomotopyCategory.singleFunctorsPostcompQuotientIso,
    HomotopyCategory.Plus.singleFunctorCompιIso, DerivedCategory.Plus.QhCompιIsoιCompQh,
    Functor.mapHomotopyCategoryPlusCompι, Functor.mapHomotopyCategoryFactors_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom, SingleFunctors.id_hom,
    NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_map, Functor.map_id,
    Category.id_comp, Category.comp_id, K, q]
  exact hComposite

end CategoryTheory.Functor.MappedSingleSourceChartShift
