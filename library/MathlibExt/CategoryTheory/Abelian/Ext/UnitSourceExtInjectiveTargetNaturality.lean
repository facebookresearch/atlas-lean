/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelClassMap
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveCocycleCoefficientReadout

/-!
# Target-model naturality of the injective unit comparison

A cochain map between K-injective target models transports the chosen unit-model
comparison whenever its augmentation square commutes, strictly or up to homotopy.
Native localized shifted Hom identifies the resulting cocycle classes. A
quasi-isomorphism of target models reflects equality of these transported classes.
The original coefficient map and both target augmentations may be noninvertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD wM

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]

section TargetComparison

variable (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {Y Y' : C} {Z : D} {I : CochainComplex D ℤ}
  {J J' : CochainComplex C ℤ} [J.IsKInjective] [J'.IsKInjective]

private lemma injectiveUnitModelMap_target_Q_of_square
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J')
    (h : DerivedCategory.Q.map j ≫ DerivedCategory.Q.map l =
      (DerivedCategory.singleFunctor C 0).map s ≫ DerivedCategory.Q.map j') :
    DerivedCategory.Q.map (injectiveUnitModelMap G i j r) ≫ DerivedCategory.Q.map l =
      DerivedCategory.Q.map (injectiveUnitModelMap G i j' (r ≫ s)) := by
  calc
    _ = inv (DerivedCategory.Q.map (injectiveUnitModelAugmentation G i)) ≫
        ((DerivedCategory.singleFunctor C 0).map r ≫
          (DerivedCategory.Q.map j ≫ DerivedCategory.Q.map l)) := by
      simp only [injectiveUnitModelMap_Q, injectiveUnitModelDerivedMap, Category.assoc]
    _ = inv (DerivedCategory.Q.map (injectiveUnitModelAugmentation G i)) ≫
        ((DerivedCategory.singleFunctor C 0).map r ≫
          ((DerivedCategory.singleFunctor C 0).map s ≫ DerivedCategory.Q.map j')) := by
      rw [h]
    _ = inv (DerivedCategory.Q.map (injectiveUnitModelAugmentation G i)) ≫
        (DerivedCategory.singleFunctor C 0).map (r ≫ s) ≫ DerivedCategory.Q.map j' := by
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := (injectiveUnitModelMap_Q G i j' (r ≫ s)).symm

/-- A commuting augmentation square transports the actual derived model comparison. -/
lemma injectiveUnitModelMap_target_naturality_Q
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J')
    (h : j ≫ l = (CochainComplex.singleFunctor C 0).map s ≫ j') :
    DerivedCategory.Q.map (injectiveUnitModelMap G i j r) ≫ DerivedCategory.Q.map l =
      DerivedCategory.Q.map (injectiveUnitModelMap G i j' (r ≫ s)) := by
  apply injectiveUnitModelMap_target_Q_of_square G i j j' r s l
  simpa only [Functor.map_comp] using congrArg (DerivedCategory.Q.map) h

/-- A homotopy of augmentation maps gives the same derived model comparison. -/
lemma injectiveUnitModelMap_target_homotopy_Q
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J')
    (h : Homotopy (j ≫ l) ((CochainComplex.singleFunctor C 0).map s ≫ j')) :
    DerivedCategory.Q.map (injectiveUnitModelMap G i j r) ≫ DerivedCategory.Q.map l =
      DerivedCategory.Q.map (injectiveUnitModelMap G i j' (r ≫ s)) := by
  apply injectiveUnitModelMap_target_Q_of_square G i j j' r s l
  simpa only [Functor.map_comp] using DerivedCategory.Q_map_eq_of_homotopy h

end TargetComparison

section TargetClasses

private lemma injectiveTarget_toShiftedHom_injective
    {K L : CochainComplex C ℤ} [L.IsKInjective] {n : ℤ}
    [HasSmallLocalizedShiftedHom.{wM}
      (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L] :
    Function.Injective (CohomologyClass.toShiftedHom : CohomologyClass K L n → _) := by
  intro x y h
  apply (CohomologyClass.equivOfIsKInjective (K := K) (L := L) (n := n)).injective
  apply (SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q).injective
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q x.toSmallShiftedHom =
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q y.toSmallShiftedHom
  simpa only [CohomologyClass.equiv_toSmallShiftedHom_eq_toShiftedHom] using h

variable (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X Y Y' : C} {Z : D} {I : CochainComplex D ℤ}
  {J J' : CochainComplex C ℤ} [J.IsKInjective] [J'.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) J']

private lemma injectiveUnitModelCocycle_target_class_of_Q
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J') (n : ℤ)
    (h : DerivedCategory.Q.map (injectiveUnitModelMap G i j r) ≫
      DerivedCategory.Q.map l =
        DerivedCategory.Q.map (injectiveUnitModelMap G i j' (r ≫ s)))
    (z : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    CohomologyClass.mk ((injectiveUnitModelCocycle F G η i j r n z).postcomp l) =
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j' (r ≫ s) n z) := by
  have hs : (DerivedCategory.Q.map (injectiveUnitModelMap G i j r))⟦n⟧' ≫
      (DerivedCategory.Q.map l)⟦n⟧' =
        (DerivedCategory.Q.map (injectiveUnitModelMap G i j' (r ≫ s)))⟦n⟧' := by
    simpa only [Functor.map_comp] using
      congrArg (fun a => (shiftFunctor (DerivedCategory C) n).map a) h
  apply injectiveTarget_toShiftedHom_injective
  rw [CohomologyClass.cocycle_postcomp_derived_readout]
  simp only [← injectiveUnitModelClassMap_mk,
    injectiveUnitModelClassMap_toShiftedHom, Category.assoc]
  rw [hs]

/-- A target-model square transports each original unit-model cocycle class. -/
lemma injectiveUnitModelCocycle_target_naturality
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J')
    (h : j ≫ l = (CochainComplex.singleFunctor C 0).map s ≫ j') (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    CohomologyClass.mk ((injectiveUnitModelCocycle F G η i j r n z).postcomp l) =
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j' (r ≫ s) n z) := by
  exact injectiveUnitModelCocycle_target_class_of_Q F G η i j j' r s l n
    (injectiveUnitModelMap_target_naturality_Q G i j j' r s l h) z

/-- Homotopic target augmentation squares give the same transported cocycle class. -/
lemma injectiveUnitModelCocycle_target_homotopy
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J')
    (h : Homotopy (j ≫ l) ((CochainComplex.singleFunctor C 0).map s ≫ j')) (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    CohomologyClass.mk ((injectiveUnitModelCocycle F G η i j r n z).postcomp l) =
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j' (r ≫ s) n z) := by
  exact injectiveUnitModelCocycle_target_class_of_Q F G η i j j' r s l n
    (injectiveUnitModelMap_target_homotopy_Q G i j j' r s l h) z

/-- A quasi-isomorphism of target models reflects equality of unit-model classes. -/
lemma injectiveUnitModelCocycle_target_class_eq_iff
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (r : G.obj Z ⟶ Y) (s : Y ⟶ Y') (l : J ⟶ J') [QuasiIso l]
    (h : j ≫ l = (CochainComplex.singleFunctor C 0).map s ≫ j') (n : ℤ)
    (z z' : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    CohomologyClass.mk (injectiveUnitModelCocycle F G η i j' (r ≫ s) n z) =
        CohomologyClass.mk (injectiveUnitModelCocycle F G η i j' (r ≫ s) n z') ↔
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n z) =
        CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n z') := by
  have hz := injectiveUnitModelCocycle_target_naturality F G η i j j' r s l h n z
  have hz' := injectiveUnitModelCocycle_target_naturality F G η i j j' r s l h n z'
  letI : HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) J :=
    (hasSmallLocalizedShiftedHom_iff_target (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) l (inferInstance : QuasiIso l)).2
        inferInstance
  constructor
  · intro hzz
    have hh := congrArg (fun x => x.toShiftedHom) (hz.trans (hzz.trans hz'.symm))
    simp only [CohomologyClass.cocycle_postcomp_derived_readout] at hh
    exact injectiveTarget_toShiftedHom_injective
      ((cancel_mono ((DerivedCategory.Q.map l)⟦n⟧')).mp hh)
  · intro hzz
    have hh := congrArg (fun x => x.toShiftedHom ≫ (DerivedCategory.Q.map l)⟦n⟧') hzz
    have hp :
        (CohomologyClass.mk ((injectiveUnitModelCocycle F G η i j r n z).postcomp l)).
            toShiftedHom =
          (CohomologyClass.mk ((injectiveUnitModelCocycle F G η i j r n z').postcomp l)).
            toShiftedHom := by
      simpa only [CohomologyClass.cocycle_postcomp_derived_readout] using hh
    exact hz.symm.trans ((injectiveTarget_toShiftedHom_injective hp).trans hz')

end TargetClasses

end CategoryTheory.Abelian.Ext
