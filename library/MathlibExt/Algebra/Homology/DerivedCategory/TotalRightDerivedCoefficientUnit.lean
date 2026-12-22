/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedKInjectiveModelUnit
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Canonical total derived coefficient maps, cochain units and computing models

A coefficient transformation induces a map between the canonical total right
derived functors by the native right-derived universal construction. The
cochain units commute with this map. The proof uses the actual homotopy-category
quotient lift, its factor isomorphisms and the native unit factorization.

For a chosen K-injective model, the canonical computing isomorphisms identify
the induced coefficient map with the coefficient cochain map on that model.
The map, its unit square and the computing isomorphisms are all constructed;
none of these agreements is an input to the statements.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

set_option quotPrecheck false in
local notation "FH" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
set_option quotPrecheck false in
local notation "GH" => G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
set_option quotPrecheck false in
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "RF" => (FH).totalRightDerived DerivedCategory.Qh W
set_option quotPrecheck false in
local notation "RG" => (GH).totalRightDerived DerivedCategory.Qh W
set_option quotPrecheck false in
local notation "uF" => (FH).totalRightDerivedUnit DerivedCategory.Qh W
set_option quotPrecheck false in
local notation "uG" => (GH).totalRightDerivedUnit DerivedCategory.Qh W

/-- The coefficient map between the actual canonical total right-derived functors. -/
def totalRightDerivedCoefficient (α : F ⟶ G) : RF ⟶ RG := by
  letI := (FH).hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  letI := (GH).hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  exact rightDerivedNatTrans RF RG uF uG W
    (whiskerRight (α.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh)

/-- The induced map satisfies the native unit factorization, rather than assuming it. -/
@[reassoc]
theorem totalRightDerivedCoefficient_unit_fac (α : F ⟶ G) :
    uF ≫ whiskerLeft DerivedCategory.Qh (totalRightDerivedCoefficient α) =
      whiskerRight (α.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh ≫ uG := by
  letI := (FH).hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  letI := (GH).hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  exact rightDerivedNatTrans_fac RF RG uF uG W
    (whiskerRight (α.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh)

private theorem mapHomotopyCategoryFactors_inv_app_eq_id
    (T : C ⥤ D) [T.Additive] (K : CochainComplex C ℤ) :
    (T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := by
  have h := ((T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K).inv_hom_id
  change (T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K ≫
    (T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K = 𝟙 _ at h
  rw [mapHomotopyCategoryFactors_hom_app, Category.comp_id] at h
  exact h

private theorem totalRightDerivedCochainUnit_app_simplified
    (T : C ⥤ D) [T.Additive] (K : CochainComplex C ℤ) :
    T.totalRightDerivedCochainUnit.app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        ((T.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh W).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
        ((T.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
          DerivedCategory.Qh W).map ((DerivedCategory.quotientCompQhIso C).hom.app K) := by
  let TK := (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let J := (HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj TK
  let TH := T.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let TD := TH.totalRightDerived DerivedCategory.Qh W
  let b := (DerivedCategory.quotientCompQhIso D).inv.app TK
  let tail : DerivedCategory.Qh.obj J ⟶ TD.obj (DerivedCategory.Q.obj K) :=
    (TH.totalRightDerivedUnit DerivedCategory.Qh W).app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
      TD.map ((DerivedCategory.quotientCompQhIso C).hom.app K)
  have hmap : DerivedCategory.Qh.map ((T.mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).inv.app K) = 𝟙 (DerivedCategory.Qh.obj J) :=
    (congrArg (fun f : J ⟶ J => DerivedCategory.Qh.map f)
      (mapHomotopyCategoryFactors_inv_app_eq_id T K)).trans (DerivedCategory.Qh.map_id J)
  change T.totalRightDerivedCochainUnit.app K = b ≫ tail
  calc
    _ = b ≫ DerivedCategory.Qh.map ((T.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv.app K) ≫ tail := T.totalRightDerivedCochainUnit_app K
    _ = b ≫ 𝟙 (DerivedCategory.Qh.obj J) ≫ tail := congrArg (fun f => b ≫ f ≫ tail) hmap
    _ = b ≫ tail := congrArg (fun f => b ≫ f) (Category.id_comp tail)

/-- The canonical cochain unit is natural in the coefficient functor. -/
@[reassoc]
theorem totalRightDerivedCochainUnit_coefficient_naturality_app
    (α : F ⟶ G) (K : CochainComplex C ℤ) :
    DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) ≫
        G.totalRightDerivedCochainUnit.app K =
      F.totalRightDerivedCochainUnit.app K ≫
        (totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K) := by
  let δ := totalRightDerivedCoefficient α
  let hK := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K
  let aK := (α.mapHomologicalComplex (ComplexShape.up ℤ)).app K
  let bF := (DerivedCategory.quotientCompQhIso D).inv.app
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let bG := (DerivedCategory.quotientCompQhIso D).inv.app
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let c := (DerivedCategory.quotientCompQhIso C).hom.app K
  have hα : (α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map aK := rfl
  have hQ : DerivedCategory.Q.map aK ≫ bG =
      bF ≫ DerivedCategory.Qh.map ((α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK) := by
    rw [hα]
    exact (DerivedCategory.quotientCompQhIso D).inv.naturality aK
  have hU : DerivedCategory.Qh.map ((α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK) ≫
      (uG).app hK = (uF).app hK ≫ δ.app (DerivedCategory.Qh.obj hK) := by
    have h := congrArg (fun θ => θ.app hK) (totalRightDerivedCoefficient_unit_fac α)
    change (uF).app hK ≫ δ.app (DerivedCategory.Qh.obj hK) =
      DerivedCategory.Qh.map ((α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK) ≫ (uG).app hK at h
    exact h.symm
  have hδ : (RF).map c ≫ δ.app (DerivedCategory.Q.obj K) =
      δ.app (DerivedCategory.Qh.obj hK) ≫ (RG).map c := δ.naturality c
  have hGUnit : G.totalRightDerivedCochainUnit.app K =
      bG ≫ (uG).app hK ≫ (RG).map c := totalRightDerivedCochainUnit_app_simplified G K
  have hFUnit : F.totalRightDerivedCochainUnit.app K =
      bF ≫ (uF).app hK ≫ (RF).map c := totalRightDerivedCochainUnit_app_simplified F K
  calc
    DerivedCategory.Q.map aK ≫ G.totalRightDerivedCochainUnit.app K =
        DerivedCategory.Q.map aK ≫ bG ≫ (uG).app hK ≫ (RG).map c :=
      congrArg (fun t => DerivedCategory.Q.map aK ≫ t) hGUnit
    _ = (DerivedCategory.Q.map aK ≫ bG) ≫ (uG).app hK ≫ (RG).map c :=
      (Category.assoc _ _ _).symm
    _ = (bF ≫ DerivedCategory.Qh.map ((α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK)) ≫
        (uG).app hK ≫ (RG).map c := congrArg (fun t => t ≫ (uG).app hK ≫ (RG).map c) hQ
    _ = bF ≫
        (DerivedCategory.Qh.map ((α.mapHomotopyCategory (ComplexShape.up ℤ)).app hK) ≫
          (uG).app hK) ≫
          (RG).map c := by simp only [Category.assoc]
    _ = bF ≫ ((uF).app hK ≫ δ.app (DerivedCategory.Qh.obj hK)) ≫ (RG).map c := by rw [hU]
    _ = (bF ≫ (uF).app hK) ≫ (δ.app (DerivedCategory.Qh.obj hK) ≫ (RG).map c) := by
      simp only [Category.assoc]
    _ = (bF ≫ (uF).app hK) ≫ ((RF).map c ≫ δ.app (DerivedCategory.Q.obj K)) := by rw [hδ]
    _ = (bF ≫ (uF).app hK ≫ (RF).map c) ≫ δ.app (DerivedCategory.Q.obj K) := by
      simp only [Category.assoc]
    _ = F.totalRightDerivedCochainUnit.app K ≫ δ.app (DerivedCategory.Q.obj K) :=
      congrArg (fun t => t ≫ δ.app (DerivedCategory.Q.obj K)) hFUnit.symm

/-- The cochain coefficient square is equality of natural transformations. -/
@[reassoc]
theorem totalRightDerivedCochainUnit_coefficient_naturality (α : F ⟶ G) :
    whiskerRight (α.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q ≫
        G.totalRightDerivedCochainUnit =
      F.totalRightDerivedCochainUnit ≫
        whiskerLeft DerivedCategory.Q (totalRightDerivedCoefficient α) := by
  ext K
  exact totalRightDerivedCochainUnit_coefficient_naturality_app α K

/-- Actual canonical K-injective charts compute the total coefficient map. -/
@[reassoc]
theorem totalRightDerivedCoefficient_comp_model_hom
    (α : F ⟶ G) (K I : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K) ≫
        (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
        DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) := by
  let δ : RF ⟶ RG := totalRightDerivedCoefficient α
  let aI := DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I)
  let unitF := F.totalRightDerivedCochainUnit.app I
  let unitG := G.totalRightDerivedCochainUnit.app I
  let invF := CategoryTheory.inv unitF
  let invG := CategoryTheory.inv unitG
  let qD := DerivedCategory.Q.map q
  have hI : aI ≫ unitG = unitF ≫ δ.app (DerivedCategory.Q.obj I) :=
    totalRightDerivedCochainUnit_coefficient_naturality_app α I
  have hFInv : unitF ≫ invF = 𝟙 _ := IsIso.hom_inv_id unitF
  have hGInv : unitG ≫ invG = 𝟙 _ := IsIso.hom_inv_id unitG
  have hInv : δ.app (DerivedCategory.Q.obj I) ≫ invG = invF ≫ aI := by
    apply (cancel_epi unitF).mp
    calc
      unitF ≫ (δ.app (DerivedCategory.Q.obj I) ≫ invG) =
          (unitF ≫ δ.app (DerivedCategory.Q.obj I)) ≫ invG := (Category.assoc _ _ _).symm
      _ = (aI ≫ unitG) ≫ invG := congrArg (fun t => t ≫ invG) hI.symm
      _ = aI ≫ (unitG ≫ invG) := Category.assoc _ _ _
      _ = aI ≫ 𝟙 _ := congrArg (fun t => aI ≫ t) hGInv
      _ = aI := Category.comp_id aI
      _ = 𝟙 _ ≫ aI := (Category.id_comp aI).symm
      _ = (unitF ≫ invF) ≫ aI := congrArg (fun t => t ≫ aI) hFInv.symm
      _ = unitF ≫ (invF ≫ aI) := Category.assoc _ _ _
  have hF : (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom = (RF).map qD ≫ invF :=
    F.totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit K I q hq
  have hG : (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom = (RG).map qD ≫ invG :=
    G.totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit K I q hq
  calc
    δ.app (DerivedCategory.Q.obj K) ≫
        (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
        δ.app (DerivedCategory.Q.obj K) ≫ (RG).map qD ≫ invG :=
      congrArg (fun t => δ.app (DerivedCategory.Q.obj K) ≫ t) hG
    _ = (δ.app (DerivedCategory.Q.obj K) ≫ (RG).map qD) ≫ invG :=
      (Category.assoc _ _ _).symm
    _ = ((RF).map qD ≫ δ.app (DerivedCategory.Q.obj I)) ≫ invG :=
      congrArg (fun t => t ≫ invG) (δ.naturality qD).symm
    _ = (RF).map qD ≫ (δ.app (DerivedCategory.Q.obj I) ≫ invG) := Category.assoc _ _ _
    _ = (RF).map qD ≫ (invF ≫ aI) := congrArg (fun t => (RF).map qD ≫ t) hInv
    _ = ((RF).map qD ≫ invF) ≫ aI := (Category.assoc _ _ _).symm
    _ = (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫ aI :=
      congrArg (fun t => t ≫ aI) hF.symm

/-- The canonical unit and coefficient computing square agree in one diagram. -/
@[reassoc]
theorem totalRightDerivedCochainUnit_coefficient_model
    (α : F ⟶ G) (K I : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) ≫
        G.totalRightDerivedCochainUnit.app K ≫
          (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      F.totalRightDerivedCochainUnit.app K ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
          DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) := by
  calc
    _ = (DerivedCategory.Q.map ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) ≫
        G.totalRightDerivedCochainUnit.app K) ≫
          (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom :=
      (Category.assoc _ _ _).symm
    _ = (F.totalRightDerivedCochainUnit.app K ≫
        (totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) ≫
          (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom := by
      rw [totalRightDerivedCochainUnit_coefficient_naturality_app]
    _ = F.totalRightDerivedCochainUnit.app K ≫
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K) ≫
          (G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom) := Category.assoc _ _ _
    _ = _ := by rw [totalRightDerivedCoefficient_comp_model_hom]

end CategoryTheory.Functor
