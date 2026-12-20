/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTermwiseInjectiveModel
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Units and K-injective model comparisons

The model comparison is built from the localized augmentation and inverse
unit on its K-injective target. After the total-derived unit, it gives the
localized termwise augmentation. The identity-model calculation and unit
naturality determine the equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
local notation "hC" =>
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C)
local notation "α" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The comparison on an identity model inverts its derived unit. -/
lemma totalRightDerivedObjIsoOfKInjectiveModel_self_unit
    (I : CochainComplex.Plus C) [I.obj.IsKInjective] :
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).app I ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel I.obj I.obj (𝟙 I.obj)
          (by infer_instance)).hom = 𝟙 _ := by
  let H := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let hI := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I.obj
  letI := H.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions hC
  letI : IsIso (α.app hI) :=
    H.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α I.obj
  let e := (DerivedCategory.quotientCompQhIso C).app I.obj
  let v : DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≅ H.obj hI :=
    (DerivedCategory.quotientCompQhIso D).symm.app _ ≪≫
      DerivedCategory.Qh.mapIso
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app I.obj)
  let u := asIso (α.app hI)
  rw [F.rightDerivedFunctorPlusToUnbounded_cochain_unit]
  dsimp only [totalRightDerivedObjIsoOfKInjectiveModel, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, asIso_hom]
  simp only [Functor.map_id, Category.id_comp]
  change (v.hom ≫ u.hom ≫ RF.map e.hom) ≫
    (RF.map e.inv ≫ u.inv ≫ v.inv) = 𝟙 _
  calc
    _ = v.hom ≫ u.hom ≫ RF.map (e.hom ≫ e.inv) ≫ u.inv ≫ v.inv := by
      simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 _ := by
      simp only [e.hom_inv_id, Functor.map_id, Category.id_comp,
        u.hom_inv_id_assoc, v.hom_inv_id]

/-- The model comparison composes the localized augmentation with its identity-model value. -/
lemma totalRightDerivedObjIsoOfKInjectiveModel_hom_factor
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      RF.map (DerivedCategory.Q.map q) ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel I I (𝟙 I)
          (by infer_instance)).hom := by
  simp only [totalRightDerivedObjIsoOfKInjectiveModel, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Functor.map_id, Category.id_comp]

/-- The unit followed by the comparison is the localized termwise augmentation. -/
@[reassoc]
lemma totalRightDerivedObjIsoOfKInjectiveModel_unit
    (K I : CochainComplex.Plus C) (q : K.obj ⟶ I.obj) (hq : QuasiIso q)
    [I.obj.IsKInjective] :
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).hom =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  let q' : K ⟶ I := ObjectProperty.homMk q
  have hn :
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) ≫
          (F.rightDerivedFunctorPlusToUnbounded hC RF α).app I =
        (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K ≫
          RF.map (DerivedCategory.Q.map q) :=
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).naturality q'
  rw [totalRightDerivedObjIsoOfKInjectiveModel_hom_factor,
    ← Category.assoc, ← hn, Category.assoc,
    totalRightDerivedObjIsoOfKInjectiveModel_self_unit, Category.comp_id]

end CategoryTheory.Functor
