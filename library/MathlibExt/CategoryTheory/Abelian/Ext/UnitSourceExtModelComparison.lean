/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Source-unit maps between cochain models

Let F be any functor and let G be an additive exact return functor.
A K-projective model of X maps to the image under G of a model of F(X).
The map represents the original source unit in the derived category.
Only the source model is required to be K-projective. The image of the
other model under G can have nonprojective terms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]

variable (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X : C} {P : CochainComplex C ℤ} {R : CochainComplex D ℤ}

/-- The mapped augmentation uses the native comparison with the single complex. -/
def mappedUnitModelAugmentation
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) :
    (G.mapHomologicalComplex (.up ℤ)).obj R ⟶
      (CochainComplex.singleFunctor C 0).obj (G.obj (F.obj X)) :=
  (G.mapHomologicalComplex (.up ℤ)).map q ≫
    (G.mapCochainComplexSingleFunctor 0).hom.app (F.obj X)

/-- An actual quasi-isomorphic augmentation stays invertible after localization. -/
instance isIsoMappedUnitModelAugmentation
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    IsIso (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q)) := by
  haveI : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map q) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology q G
  dsimp only [mappedUnitModelAugmentation]
  rw [Functor.map_comp]
  infer_instance

/-- The cochain augmentation and the exact-functor derived comparison agree. -/
lemma mappedUnitModelAugmentation_Q
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) :
    DerivedCategory.Q.map (mappedUnitModelAugmentation F G q) =
      G.mapDerivedCategoryFactors.inv.app R ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
          (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) := by
  rw [mappedUnitModelAugmentation, Functor.map_comp]
  rw [← G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  change DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map q) ≫
      G.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor D 0).obj
        (F.obj X)) ≫ (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) = _
  simpa only [Functor.comp_map] using
    G.mapDerivedCategoryFactors.inv.naturality_assoc q
      ((G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X))

/-- The unit determines a derived morphism to the actual mapped model. -/
def unitModelDerivedMap
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    DerivedCategory.Q.obj P ⟶
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj R) :=
  DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
    inv (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q))

/-- The derived model map recovers the original source unit after augmentation. -/
lemma unitModelDerivedMap_augmentation
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    unitModelDerivedMap F G η p q ≫
        DerivedCategory.Q.map (mappedUnitModelAugmentation F G q) =
      DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctor C 0).map (η.app X) := by
  simp only [unitModelDerivedMap, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

private lemma exists_cochain_map_of_kprojective
    {K L : CochainComplex C ℤ} [K.IsKProjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let Qh := HomotopyCategory.quotient C (.up ℤ)
  obtain ⟨a, ha⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective K (Qh.obj L)).surjective
      ((DerivedCategory.quotientCompQhIso C).hom.app K ≫ f ≫
        (DerivedCategory.quotientCompQhIso C).inv.app L)
  let g : K ⟶ L := Qh.preimage a
  have hg : Qh.map g = a := Qh.map_preimage a
  refine ⟨g, ?_⟩
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app K)).mp
  have h := DerivedCategory.quotientCompQhIso_hom_naturality g
  change DerivedCategory.Qh.map (Qh.map g) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app L =
      (DerivedCategory.quotientCompQhIso C).hom.app K ≫ DerivedCategory.Q.map g at h
  rw [hg, ha] at h
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using h.symm

/-- Source K-projectivity supplies an actual cochain map representing the unit. -/
lemma exists_unitModelMap [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    ∃ u : P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj R,
      DerivedCategory.Q.map u = unitModelDerivedMap F G η p q := by
  exact exists_cochain_map_of_kprojective (unitModelDerivedMap F G η p q)

/-- Choose a cochain representative of the source unit between the two models. -/
def unitModelMap [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj R :=
  Classical.choose (exists_unitModelMap F G η p q)

/-- The chosen cochain map has the specified derived source-unit morphism. -/
lemma unitModelMap_Q [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    DerivedCategory.Q.map (unitModelMap F G η p q) =
      unitModelDerivedMap F G η p q :=
  Classical.choose_spec (exists_unitModelMap F G η p q)

/-- The chosen map satisfies the actual augmentation equation in the derived category. -/
lemma unitModelMap_augmentation [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    DerivedCategory.Q.map (unitModelMap F G η p q ≫
        mappedUnitModelAugmentation F G q) =
      DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctor C 0).map (η.app X) := by
  rw [Functor.map_comp, unitModelMap_Q, unitModelDerivedMap_augmentation]

end CategoryTheory.Abelian.Ext
