/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelClassMap
public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransferDerivedReadout
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveCochainExtReadout

/-!
# Original Ext classes in the injective unit-model comparison

Native K-injective cohomology identifies a class read through the
original target augmentation. The actual unit-model cocycle maps this
class to the original source-unit Ext transfer read in the chosen
K-injective model of Y. No injectivity of the returned model is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD wC wD wMD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  [HasExt.{wC} C] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X Y : C} {Z : D} {I : CochainComplex D ℤ} [I.IsKInjective]
  {J : CochainComplex C ℤ} [J.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wMD} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I]

private def injectiveOriginalModelClass
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I)
    {n : ℕ} (a : Ext.{wD} (F.obj X) Z n) :
    CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ) :=
  (CohomologyClass.equivOfIsKInjective
    (K := (CochainComplex.singleFunctor D 0).obj (F.obj X))
    (L := I) (n := (n : ℤ))).symm
      ((SmallShiftedHom.equiv (HomologicalComplex.quasiIso D (.up ℤ))
        DerivedCategory.Q).symm (a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧'))

private lemma injectiveOriginalModelClass_toShiftedHom
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I)
    {n : ℕ} (a : Ext.{wD} (F.obj X) Z n) :
    (injectiveOriginalModelClass F i a).toShiftedHom =
      a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧' := by
  rw [← CohomologyClass.equiv_toSmallShiftedHom_eq_toShiftedHom]
  let κ := CohomologyClass.equivOfIsKInjective
    (K := (CochainComplex.singleFunctor D 0).obj (F.obj X)) (L := I) (n := (n : ℤ))
  let ε := SmallShiftedHom.equiv (HomologicalComplex.quasiIso D (.up ℤ)) DerivedCategory.Q
  change ε (κ (κ.symm (ε.symm (a.hom ≫
    (DerivedCategory.Q.map i)⟦(n : ℤ)⟧')))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An actual source cocycle maps to the original Ext transfer in the injective target model. -/
lemma exists_injectiveUnitModelCocycle_original
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    ∃ f : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ),
      (CohomologyClass.mk f).toShiftedHom =
          a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧' ∧
        (CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r (n : ℤ) f)).toShiftedHom =
          (unitSourceExtTransfer F G η r n a).hom ≫
            (DerivedCategory.Q.map j)⟦(n : ℤ)⟧' := by
  obtain ⟨f, hf⟩ := (injectiveOriginalModelClass F i a).mk_surjective
  refine ⟨f, ?_, ?_⟩
  · simpa only [hf] using injectiveOriginalModelClass_toShiftedHom F i a
  · rw [← injectiveUnitModelClassMap_mk F G η i j r (n : ℤ) f, hf,
      injectiveUnitModelClassMap_toShiftedHom, injectiveOriginalModelClass_toShiftedHom]
    have hp : (a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧').map G.mapDerivedCategory =
        a.hom.map G.mapDerivedCategory ≫
          (G.mapDerivedCategory.map (DerivedCategory.Q.map i))⟦(n : ℤ)⟧' := by
      simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
        Functor.commShiftIso_hom_naturality]
    have ht : (G.mapDerivedCategory.map (DerivedCategory.Q.map i))⟦(n : ℤ)⟧' ≫
        (G.mapDerivedCategoryFactors.hom.app I)⟦(n : ℤ)⟧' ≫
          (DerivedCategory.Q.map (injectiveUnitModelMap G i j r))⟦(n : ℤ)⟧' =
        ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦(n : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctor C 0).map r)⟦(n : ℤ)⟧' ≫
            (DerivedCategory.Q.map j)⟦(n : ℤ)⟧' := by
      simpa only [Functor.map_comp, Category.assoc] using congrArg
        (fun k => (shiftFunctor (DerivedCategory C) (n : ℤ)).map k)
        (injectiveUnitModelMap_Q_factor G i j r)
    rw [hp, Category.assoc, ht]
    simp only [unitSourceExtTransfer_hom, Category.assoc]

end CategoryTheory.Abelian.Ext
