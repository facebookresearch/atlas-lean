/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Unit comparison into a K-injective model

An exact return functor maps an augmentation of Z to an augmentation
of G(Z). Target K-injectivity supplies a cochain comparison extending
the original coefficient map G(Z) → Y. The mapped model is not assumed
K-injective. The source unit is represented by its actual single-complex map.
The augmentation into the original target model may be arbitrary;
quasi-isomorphy is needed separately for faithful detection of classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {Y : C} {Z : D} {I : CochainComplex D ℤ} {J : CochainComplex C ℤ}

/-- The exact return functor maps the target-model augmentation. -/
def injectiveUnitModelAugmentation
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) :
    (CochainComplex.singleFunctor C 0).obj (G.obj Z) ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj I :=
  (G.mapCochainComplexSingleFunctor 0).inv.app Z ≫
    (G.mapHomologicalComplex (.up ℤ)).map i

/-- A quasi-isomorphic augmentation gives an invertible localized mapped augmentation. -/
instance isIsoInjectiveUnitModelAugmentation
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i] :
    IsIso (DerivedCategory.Q.map (injectiveUnitModelAugmentation G i)) := by
  haveI : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map i) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology i G
  dsimp only [injectiveUnitModelAugmentation]
  rw [Functor.map_comp]
  infer_instance

/-- The mapped augmentation agrees with the native exact-functor factors. -/
lemma injectiveUnitModelAugmentation_Q
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) :
    DerivedCategory.Q.map (injectiveUnitModelAugmentation G i) =
      (G.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map i) ≫
          G.mapDerivedCategoryFactors.hom.app I := by
  rw [injectiveUnitModelAugmentation, Functor.map_comp,
    ← G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app,
    Category.assoc, ← G.mapDerivedCategoryFactors_hom_naturality i]

/-- The original coefficient arrow determines the derived target-model comparison. -/
def injectiveUnitModelDerivedMap
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I) ⟶
      DerivedCategory.Q.obj J :=
  inv (DerivedCategory.Q.map (injectiveUnitModelAugmentation G i)) ≫
    (DerivedCategory.singleFunctor C 0).map r ≫ DerivedCategory.Q.map j

private lemma exists_cochain_map_to_kinjective
    {A B : CochainComplex C ℤ} [B.IsKInjective]
    (f : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B) :
    ∃ g : A ⟶ B, DerivedCategory.Q.map g = f := by
  let Qh := HomotopyCategory.quotient C (.up ℤ)
  obtain ⟨a, ha⟩ :=
    (CochainComplex.IsKInjective.Qh_map_bijective (Qh.obj A) B).surjective
      ((DerivedCategory.quotientCompQhIso C).hom.app A ≫ f ≫
        (DerivedCategory.quotientCompQhIso C).inv.app B)
  let g : A ⟶ B := Qh.preimage a
  have hg : Qh.map g = a := Qh.map_preimage a
  refine ⟨g, ?_⟩
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app A)).mp
  have h := DerivedCategory.quotientCompQhIso_hom_naturality g
  change DerivedCategory.Qh.map (Qh.map g) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app B =
      (DerivedCategory.quotientCompQhIso C).hom.app A ≫ DerivedCategory.Q.map g at h
  rw [hg, ha] at h
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using h.symm

/-- Target K-injectivity earns an actual cochain comparison extending the coefficient map. -/
lemma exists_injectiveUnitModelMap [J.IsKInjective]
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    ∃ h : (G.mapHomologicalComplex (.up ℤ)).obj I ⟶ J,
      DerivedCategory.Q.map h = injectiveUnitModelDerivedMap G i j r := by
  exact exists_cochain_map_to_kinjective (injectiveUnitModelDerivedMap G i j r)

/-- Choose the actual cochain comparison into the K-injective original target model. -/
def injectiveUnitModelMap [J.IsKInjective]
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    (G.mapHomologicalComplex (.up ℤ)).obj I ⟶ J :=
  Classical.choose (exists_injectiveUnitModelMap G i j r)

/-- The chosen cochain comparison has the original derived coefficient morphism. -/
lemma injectiveUnitModelMap_Q [J.IsKInjective]
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    DerivedCategory.Q.map (injectiveUnitModelMap G i j r) =
      injectiveUnitModelDerivedMap G i j r :=
  Classical.choose_spec (exists_injectiveUnitModelMap G i j r)

/-- The mapped augmentation recovers the actual coefficient arrow after comparison. -/
lemma injectiveUnitModelMap_augmentation [J.IsKInjective]
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    DerivedCategory.Q.map (injectiveUnitModelAugmentation G i ≫
        injectiveUnitModelMap G i j r) =
      (DerivedCategory.singleFunctor C 0).map r ≫ DerivedCategory.Q.map j := by
  rw [Functor.map_comp, injectiveUnitModelMap_Q]
  simp only [injectiveUnitModelDerivedMap, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The actual source unit maps a single complex into its returned single complex. -/
def injectiveUnitSourceMap (F : C ⥤ D) (η : 𝟭 C ⟶ F ⋙ G) (X : C) :
    (CochainComplex.singleFunctor C 0).obj X ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj
        ((CochainComplex.singleFunctor D 0).obj (F.obj X)) :=
  (CochainComplex.singleFunctor C 0).map (η.app X) ≫
    (G.mapCochainComplexSingleFunctor 0).inv.app (F.obj X)

/-- The original unit and native single-functor comparison give the source morphism. -/
lemma injectiveUnitSourceMap_Q (F : C ⥤ D) (η : 𝟭 C ⟶ F ⋙ G) (X : C) :
    DerivedCategory.Q.map (injectiveUnitSourceMap G F η X) =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) ≫
          G.mapDerivedCategoryFactors.hom.app
            ((CochainComplex.singleFunctor D 0).obj (F.obj X)) := by
  rw [injectiveUnitSourceMap, Functor.map_comp, DerivedCategory.Q_map_single_map,
    ← G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app]

/-- The source-unit map cancels the mapped-model factor at the original single object. -/
@[reassoc]
lemma injectiveUnitSourceMap_Q_factor (F : C ⥤ D) (η : 𝟭 C ⟶ F ⋙ G) (X : C) :
    DerivedCategory.Q.map (injectiveUnitSourceMap G F η X) ≫
        G.mapDerivedCategoryFactors.inv.app
          ((CochainComplex.singleFunctor D 0).obj (F.obj X)) =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) := by
  rw [injectiveUnitSourceMap_Q]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The target comparison reads the coefficient arrow through the actual augmentation. -/
lemma injectiveUnitModelMap_Q_factor [J.IsKInjective]
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (r : G.obj Z ⟶ Y) :
    G.mapDerivedCategory.map (DerivedCategory.Q.map i) ≫
        G.mapDerivedCategoryFactors.hom.app I ≫
          DerivedCategory.Q.map (injectiveUnitModelMap G i j r) =
      (G.mapDerivedCategorySingleFunctor 0).hom.app Z ≫
        (DerivedCategory.singleFunctor C 0).map r ≫ DerivedCategory.Q.map j := by
  have h := congrArg
    (fun f => (G.mapDerivedCategorySingleFunctor 0).hom.app Z ≫ f)
    (injectiveUnitModelMap_augmentation G i j r)
  rw [Functor.map_comp, injectiveUnitModelAugmentation_Q] at h
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using h

end CategoryTheory.Abelian.Ext
