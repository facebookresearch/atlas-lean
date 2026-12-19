/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtModelClassMap
public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransferDerivedReadout
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveCochainExtReadout

/-!
# Original Ext readout of the mapped unit-model class

Read an Ext class in a K-projective model of F(X). Applying the actual
unit-model class map gives its original Ext transfer, read in the chosen
model of X. The comparison uses the native exact-functor factors and the
original source unit. The mapped second model is not assumed projective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD wC wD wMC wMD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  [HasExt.{wC} C] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X Y : C} {Z : D} {P : CochainComplex C ℤ} [P.IsKProjective]
  {R : CochainComplex D ℤ} [R.IsKProjective]

private lemma unitModelAugmentation_inverse
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    inv (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q)) ≫
        G.mapDerivedCategoryFactors.inv.app R ≫
          G.mapDerivedCategory.map (DerivedCategory.Q.map q) =
      (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) := by
  apply (cancel_mono ((G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X))).mp
  simp only [Category.assoc, ← mappedUnitModelAugmentation_Q,
    IsIso.inv_hom_id, Iso.inv_hom_id_app]

variable
  [HasSmallLocalizedShiftedHom.{wMC} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P
    ((CochainComplex.singleFunctor C 0).obj Y)]
  [HasSmallLocalizedShiftedHom.{wMD} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ R
    ((CochainComplex.singleFunctor D 0).obj Z)]

/-- The actual model class map agrees with the original source-unit Ext transfer. -/
lemma unitModelClassMap_extReadout
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    unitModelClassMap F G η p q r (n : ℤ) (CohomologyClass.extReadout q a) =
      CohomologyClass.extReadout p (unitSourceExtTransfer F G η r n a) := by
  apply CohomologyClass.toShiftedHom_injective_of_isKProjective
  rw [unitModelClassMap_toShiftedHom]
  simp only [CohomologyClass.extReadout_toShiftedHom]
  rw [unitModelMap_Q, unitModelDerivedMap, unitSourceExtTransfer_hom]
  have hp : (DerivedCategory.Q.map q ≫ a.hom).map G.mapDerivedCategory =
      G.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫ a.hom.map G.mapDerivedCategory := by
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [hp]
  simpa only [Category.assoc] using congrArg
    (fun k => DerivedCategory.Q.map p ≫
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫ k ≫
        a.hom.map G.mapDerivedCategory ≫
          ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦(n : ℤ)⟧' ≫
            ((DerivedCategory.singleFunctor C 0).map r)⟦(n : ℤ)⟧')
    (unitModelAugmentation_inverse F G q)

/-- Every original class has a cocycle whose explicit image gives its transferred readout. -/
lemma exists_unitModelCocycle_extReadout
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    ∃ f : Cocycle R ((CochainComplex.singleFunctor D 0).obj Z) (n : ℤ),
      CohomologyClass.mk f = CohomologyClass.extReadout q a ∧
        CohomologyClass.mk (unitModelCocycle F G η p q r (n : ℤ) f) =
          CohomologyClass.extReadout p (unitSourceExtTransfer F G η r n a) := by
  obtain ⟨f, hf⟩ := (CohomologyClass.extReadout q a).mk_surjective
  refine ⟨f, hf, ?_⟩
  rw [← unitModelClassMap_mk, hf, unitModelClassMap_extReadout]

/-- A quasi-isomorphic original model detects zero transfer from the explicit class. -/
lemma unitModelClassMap_extReadout_zero_iff
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X) [QuasiIso p]
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    unitModelClassMap F G η p q r (n : ℤ) (CohomologyClass.extReadout q a) =
        CohomologyClass.extReadout p (0 : Ext.{wC} X Y n) ↔
      unitSourceExtTransfer F G η r n a = 0 := by
  rw [unitModelClassMap_extReadout]
  exact (CohomologyClass.extReadout_injective p).eq_iff

end CategoryTheory.Abelian.Ext
