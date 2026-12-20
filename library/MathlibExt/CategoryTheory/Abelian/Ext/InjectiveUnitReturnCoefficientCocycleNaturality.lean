/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelRange
public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveTargetNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtReturnCoefficientNaturality

/-!
# Return-functor and target-coefficient cocycle naturality

An arbitrary natural transformation between exact return functors changes the
source unit and the actual target composite. Original Ext representatives in
K-injective models give equal returned cocycle classes. This equality also
commutes with the original target coefficient map and a compatible native
cochain model map. The source functor remains arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD wC wD wMC wMD wMC'

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  [HasExt.{wC} C] [HasExt.{wD} D]
  (F : C ⥤ D) (G H : D ⥤ C) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (η : 𝟭 C ⟶ F ⋙ G) (τ : G ⟶ H)
  {X Y Y' : C} {Z : D} {I : CochainComplex D ℤ} [I.IsKInjective]
  {J J' : CochainComplex C ℤ} [J.IsKInjective] [J'.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wMD} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I]
  [HasSmallLocalizedShiftedHom.{wMC} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) J]
  [HasSmallLocalizedShiftedHom.{wMC'} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) J']

private lemma targetReadout_injective
    {P L : CochainComplex C ℤ} [L.IsKInjective] {n : ℤ}
    [HasSmallLocalizedShiftedHom.{wMC} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P L] :
    Function.Injective (CohomologyClass.toShiftedHom : CohomologyClass P L n → _) := by
  intro x y h
  apply (CohomologyClass.equivOfIsKInjective (K := P) (L := L) (n := n)).injective
  apply (SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q).injective
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q x.toSmallShiftedHom =
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q y.toSmallShiftedHom
  simpa only [CohomologyClass.equiv_toSmallShiftedHom_eq_toShiftedHom] using h

/-- Return-functor naturality gives equality of the actual original-model cocycle classes. -/
lemma injectiveUnitModelCocycle_return_natTrans
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (s : H.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n)
    (z : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ))
    (hz : (CohomologyClass.mk z).toShiftedHom =
      a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧') :
    CohomologyClass.mk (injectiveUnitModelCocycle F G η i j (τ.app Z ≫ s) (n : ℤ) z) =
      CohomologyClass.mk (injectiveUnitModelCocycle F H
        (η ≫ Functor.whiskerLeft F τ) i j s (n : ℤ) z) := by
  apply targetReadout_injective
  simp only [← injectiveUnitModelClassMap_mk]
  rw [injectiveUnitModelClassMap_original_readout F G η i j (τ.app Z ≫ s) n a _ hz,
    injectiveUnitModelClassMap_original_readout F H (η ≫ Functor.whiskerLeft F τ) i j s n a _ hz,
    unitSourceExtTransfer_return_natTrans F G H η τ s n a]

/-- An original target coefficient square commutes with changing the exact return functor. -/
lemma injectiveUnitModelCocycle_return_target_coefficient
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (s : H.obj Z ⟶ Y) (f : Y ⟶ Y') (l : J ⟶ J')
    (w : j ≫ l = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (a : Ext.{wD} (F.obj X) Z n)
    (z : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ))
    (hz : (CohomologyClass.mk z).toShiftedHom =
      a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧') :
    CohomologyClass.mk
        ((injectiveUnitModelCocycle F G η i j (τ.app Z ≫ s) (n : ℤ) z).postcomp l) =
      CohomologyClass.mk (injectiveUnitModelCocycle F H
        (η ≫ Functor.whiskerLeft F τ) i j' (s ≫ f) (n : ℤ) z) := by
  have hg := injectiveUnitModelCocycle_target_naturality F G η i j j'
    (τ.app Z ≫ s) f l w (n : ℤ) z
  have hr := injectiveUnitModelCocycle_return_natTrans F G H η τ i j' (s ≫ f) n a z hz
  exact hg.trans (by simpa only [Category.assoc] using hr)

end CategoryTheory.Abelian.Ext
