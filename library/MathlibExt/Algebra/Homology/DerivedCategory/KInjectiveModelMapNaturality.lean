/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveModelUnitCharacteristic

/-!
# Naturality of K-injective model comparisons

The model isomorphism factors through the unit on its K-injective target.
A commuting augmentation square realizes the derived map. The augmentation
maps are quasi-isomorphisms; the map between the source complexes is arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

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

/-- The inverse model comparison is its target unit followed by the derived augmentation inverse. -/
lemma totalRightDerivedObjIsoOfKInjectiveModel_inv_unit_factor
    (K I : CochainComplex.Plus C) (q : K.obj ⟶ I.obj) (hq : QuasiIso q)
    [I.obj.IsKInjective] :
    letI : IsIso (DerivedCategory.Q.map q) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso q).mpr hq
    (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).inv =
      (F.rightDerivedFunctorPlusToUnbounded hC RF α).app I ≫
        inv (RF.map (DerivedCategory.Q.map q)) := by
  letI : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso q).mpr hq
  apply (cancel_mono
    (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).hom).1
  rw [Iso.inv_hom_id, F.totalRightDerivedObjIsoOfKInjectiveModel_hom_factor]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  exact (F.totalRightDerivedObjIsoOfKInjectiveModel_self_unit I).symm

/-- Compatible K-injective augmentations compute the derived image of the source map. -/
lemma totalRightDerivedObjIsoOfKInjectiveModel_inv_naturality
    (K I L J : CochainComplex.Plus C)
    (q : K.obj ⟶ I.obj) (hq : QuasiIso q) [I.obj.IsKInjective]
    (q' : L.obj ⟶ J.obj) (hq' : QuasiIso q') [J.obj.IsKInjective]
    (f : K.obj ⟶ L.obj) (m : I.obj ⟶ J.obj) (hm : q ≫ m = f ≫ q') :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel L.obj J.obj q' hq').inv =
      (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).inv ≫
        RF.map (DerivedCategory.Q.map f) := by
  letI : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso q).mpr hq
  letI : IsIso (DerivedCategory.Q.map q') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso q').mpr hq'
  have hu :
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) ≫
          (F.rightDerivedFunctorPlusToUnbounded hC RF α).app J =
        (F.rightDerivedFunctorPlusToUnbounded hC RF α).app I ≫
          RF.map (DerivedCategory.Q.map m) :=
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).naturality m
  have hr : RF.map (DerivedCategory.Q.map q) ≫ RF.map (DerivedCategory.Q.map m) =
      RF.map (DerivedCategory.Q.map f) ≫ RF.map (DerivedCategory.Q.map q') := by
    simpa only [Functor.map_comp] using
      congrArg (fun v => RF.map (DerivedCategory.Q.map v)) hm
  have ht : RF.map (DerivedCategory.Q.map m) ≫ inv (RF.map (DerivedCategory.Q.map q')) =
      inv (RF.map (DerivedCategory.Q.map q)) ≫ RF.map (DerivedCategory.Q.map f) := by
    apply (cancel_epi (RF.map (DerivedCategory.Q.map q))).1
    rw [← Category.assoc, hr]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [F.totalRightDerivedObjIsoOfKInjectiveModel_inv_unit_factor,
    F.totalRightDerivedObjIsoOfKInjectiveModel_inv_unit_factor]
  rw [← Category.assoc, hu, Category.assoc, ht, Category.assoc]

end CategoryTheory.Functor
