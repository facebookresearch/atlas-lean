/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveModelMapNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedVerticalTruncation
public import MathlibExt.Algebra.Homology.LowestDegreeSingleHomologyCharacteristic

/-!
# Cochain single-object units and K-injective models

The lowest-degree single chart and homology factorization give the
cochain single-object unit. Naturality at a map into a K-injective model
and inversion of its augmentation give the model characteristic. The
comparison applies to arbitrary maps from the single complex to the source.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
local notation "hC" =>
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C)
local notation "α" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The single-object unit is expressed in its cochain homology chart. -/
def totalRightDerivedCochainSingleUnit (M : C) (n : ℤ) :
    F.obj M ⟶ (F.totalRightDerivedHomologyOnPlus n).obj
      (DerivedCategory.Plus.Q.obj (⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M,
        ⟨n, by infer_instance⟩⟩ : CochainComplex.Plus C)) := by
  let S : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M, ⟨n, by infer_instance⟩⟩
  exact (F.lowestDegreeSingleHomologyIso M n).inv ≫
    (DerivedCategory.homologyFunctorFactors D n).inv.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫
    (DerivedCategory.homologyFunctor D n).map
      ((F.rightDerivedFunctorPlusToUnbounded hC RF α).app S)

/-- A map from a single complex into a cochain source is realized through its K-injective model. -/
lemma totalRightDerivedCochainSingleUnit_model
    (M : C) (n : ℤ) (K I : CochainComplex.Plus C)
    (q : K.obj ⟶ I.obj) (hq : QuasiIso q) [I.obj.IsKInjective]
    (l : (⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M,
      ⟨n, by infer_instance⟩⟩ : CochainComplex.Plus C) ⟶ K) :
    (F.lowestDegreeSingleHomologyIso M n).inv ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (l ≫ q)) n ≫
        (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).inv =
      F.totalRightDerivedCochainSingleUnit M n ≫
        (F.totalRightDerivedHomologyOnPlus n).map (DerivedCategory.Plus.Q.map l) := by
  let S : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M, ⟨n, by infer_instance⟩⟩
  let v : S.obj ⟶ I.obj := l ≫ q
  let H := DerivedCategory.homologyFunctor D n
  let δ := (DerivedCategory.homologyFunctorFactors D n).inv
  let U := F.rightDerivedFunctorPlusToUnbounded hC RF α
  letI : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso q).mpr hq
  have hd : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) n ≫
        δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) =
      δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫
        H.map (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v)) :=
    δ.naturality ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v)
  have hu : DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) ≫
        U.app I = U.app S ≫ RF.map (DerivedCategory.Q.map v) := U.naturality v
  have ha : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) n ≫
        δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫ H.map (U.app I) =
      δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫
        H.map (U.app S) ≫ H.map (RF.map (DerivedCategory.Q.map v)) := by
    rw [← Category.assoc, hd, Category.assoc, ← Functor.map_comp, hu, Functor.map_comp]
  have hv : RF.map (DerivedCategory.Q.map v) ≫ inv (RF.map (DerivedCategory.Q.map q)) =
      RF.map (DerivedCategory.Q.map l) := by
    simp only [v, Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change (F.lowestDegreeSingleHomologyIso M n).inv ≫
      homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) n ≫
      δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫
      H.map (F.totalRightDerivedObjIsoOfKInjectiveModel K.obj I.obj q hq).inv = _
  calc
    _ = (F.lowestDegreeSingleHomologyIso M n).inv ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map v) n ≫
        δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj) ≫
        H.map (U.app I) ≫ H.map (inv (RF.map (DerivedCategory.Q.map q))) := by
      rw [F.totalRightDerivedObjIsoOfKInjectiveModel_inv_unit_factor, Functor.map_comp]
    _ = (F.lowestDegreeSingleHomologyIso M n).inv ≫
        (δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫
          H.map (U.app S) ≫ H.map (RF.map (DerivedCategory.Q.map v))) ≫
        H.map (inv (RF.map (DerivedCategory.Q.map q))) := by
      simpa only [Category.assoc] using congrArg
        (fun f => (F.lowestDegreeSingleHomologyIso M n).inv ≫ f ≫
          H.map (inv (RF.map (DerivedCategory.Q.map q)))) ha
    _ = (F.lowestDegreeSingleHomologyIso M n).inv ≫
        δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫ H.map (U.app S) ≫
        H.map (RF.map (DerivedCategory.Q.map v) ≫ inv (RF.map (DerivedCategory.Q.map q))) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (F.lowestDegreeSingleHomologyIso M n).inv ≫
        δ.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S.obj) ≫ H.map (U.app S) ≫
        H.map (RF.map (DerivedCategory.Q.map l)) := by rw [hv]
    _ = _ := by
      dsimp only [totalRightDerivedCochainSingleUnit, totalRightDerivedHomologyOnPlus,
        Functor.comp_map]
      simp only [Category.assoc]

end CategoryTheory.Functor
