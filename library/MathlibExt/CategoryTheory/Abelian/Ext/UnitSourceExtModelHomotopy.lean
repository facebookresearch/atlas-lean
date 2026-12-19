/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtModelComparison

/-!
# Homotopies of source-unit model maps

The chosen unit model map depends only on the homotopy class of the
source augmentation. A map of target models compatible with augmentation
gives the corresponding homotopy square after the exact return functor.
K-projectivity is imposed on the original source model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]

private lemma Qh_quotient_map_formula {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) =
      (DerivedCategory.quotientCompQhIso C).hom.app K ≫ DerivedCategory.Q.map f ≫
        (DerivedCategory.quotientCompQhIso C).inv.app L := by
  have h := congrArg
    (fun a => (DerivedCategory.quotientCompQhIso C).hom.app K ≫ a)
    (DerivedCategory.quotientCompQhIso_inv_naturality f).symm
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using h

private lemma exists_homotopy_of_Q_map_eq {K L : CochainComplex C ℤ}
    [K.IsKProjective] (f g : K ⟶ L)
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Nonempty (Homotopy f g) := by
  have hq : (HomotopyCategory.quotient C (.up ℤ)).map f =
      (HomotopyCategory.quotient C (.up ℤ)).map g := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient C (.up ℤ)).obj L)).injective
    rw [Qh_quotient_map_formula, Qh_quotient_map_formula, h]
  exact ⟨HomotopyCategory.homotopyOfEq f g hq⟩

variable (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X : C} {P P' : CochainComplex C ℤ} {R R' : CochainComplex D ℤ}

/-- Homotopic source augmentations produce homotopic unit model maps. -/
lemma unitModelMap_homotopy_source [P.IsKProjective]
    (p p' : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (h : Homotopy p p') :
    Nonempty (Homotopy (unitModelMap F G η p q) (unitModelMap F G η p' q)) := by
  apply exists_homotopy_of_Q_map_eq
  have hq := DerivedCategory.Q_map_eq_of_homotopy h
  simpa only [unitModelMap_Q, unitModelDerivedMap] using
    congrArg (fun a => a ≫ (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
      inv (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q))) hq

/-- A homotopy-compatible map of source models gives the unit model square. -/
lemma unitModelMap_homotopy_source_model [P.IsKProjective] [P'.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (p' : P' ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (v : P' ⟶ P) (h : Homotopy (v ≫ p) p') :
    Nonempty (Homotopy (v ≫ unitModelMap F G η p q)
      (unitModelMap F G η p' q)) := by
  apply exists_homotopy_of_Q_map_eq
  have hq := DerivedCategory.Q_map_eq_of_homotopy h
  rw [Functor.map_comp] at hq
  simpa only [Functor.map_comp, unitModelMap_Q, unitModelDerivedMap, Category.assoc] using
    congrArg (fun a => a ≫ (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
      inv (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q))) hq

/-- A map between target models commutes with the mapped augmentation. -/
lemma mappedUnitModelAugmentation_comp
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X))
    (q' : R' ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X))
    (b : R ⟶ R') (h : b ≫ q' = q) :
    (G.mapHomologicalComplex (.up ℤ)).map b ≫ mappedUnitModelAugmentation F G q' =
      mappedUnitModelAugmentation F G q := by
  dsimp only [mappedUnitModelAugmentation]
  rw [← Category.assoc, ← Functor.map_comp, h]

/-- The unit maps are homotopy-compatible with an actual target-model map. -/
lemma unitModelMap_homotopy_target_model [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (q' : R' ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q']
    (b : R ⟶ R') (h : b ≫ q' = q) :
    Nonempty (Homotopy (unitModelMap F G η p q ≫
      (G.mapHomologicalComplex (.up ℤ)).map b) (unitModelMap F G η p q')) := by
  apply exists_homotopy_of_Q_map_eq
  have hq := congrArg DerivedCategory.Q.map
    (mappedUnitModelAugmentation_comp F G q q' b h)
  rw [Functor.map_comp] at hq
  apply (cancel_mono (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q'))).mp
  rw [Functor.map_comp, Category.assoc, hq]
  simp only [unitModelMap_Q, unitModelDerivedMap_augmentation]

/-- A homotopy of target augmentations gives the same unit-map homotopy square. -/
lemma unitModelMap_homotopy_target [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (q' : R' ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q']
    (b : R ⟶ R') (h : Homotopy (b ≫ q') q) :
    Nonempty (Homotopy (unitModelMap F G η p q ≫
      (G.mapHomologicalComplex (.up ℤ)).map b) (unitModelMap F G η p q')) := by
  apply exists_homotopy_of_Q_map_eq
  have ha := (G.mapHomotopy h).compRight
    ((G.mapCochainComplexSingleFunctor 0).hom.app (F.obj X))
  have hq : DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map b) ≫
      DerivedCategory.Q.map (mappedUnitModelAugmentation F G q') =
      DerivedCategory.Q.map (mappedUnitModelAugmentation F G q) := by
    simpa only [mappedUnitModelAugmentation, Functor.map_comp, Category.assoc] using
      DerivedCategory.Q_map_eq_of_homotopy ha
  apply (cancel_mono (DerivedCategory.Q.map (mappedUnitModelAugmentation F G q'))).mp
  rw [Functor.map_comp, Category.assoc, hq]
  simp only [unitModelMap_Q, unitModelDerivedMap_augmentation]

section ReturnCoefficients

variable (H : D ⥤ C) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] (τ : G ⟶ H)

private lemma mappedUnitModelAugmentation_return_Q
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) :
    DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app R) ≫
        DerivedCategory.Q.map (mappedUnitModelAugmentation F H q) =
      DerivedCategory.Q.map (mappedUnitModelAugmentation F G q) ≫
        (DerivedCategory.singleFunctor C 0).map (τ.app (F.obj X)) := by
  rw [mappedUnitModelAugmentation_Q, mappedUnitModelAugmentation_Q]
  have hn := τ.mapDerivedCategory.naturality_assoc (DerivedCategory.Q.map q)
    ((H.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X))
  change G.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
      τ.mapDerivedCategory.app ((DerivedCategory.singleFunctor D 0).obj (F.obj X)) ≫
        (H.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) =
      τ.mapDerivedCategory.app (DerivedCategory.Q.obj R) ≫
        H.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
          (H.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) at hn
  rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj] at hn
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at hn
  change DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app R) ≫
      H.mapDerivedCategoryFactors.inv.app R ≫
        H.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
          (H.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) =
      G.mapDerivedCategoryFactors.inv.app R ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
          (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) ≫
            (DerivedCategory.singleFunctor C 0).map (τ.app (F.obj X))
  calc
    _ = G.mapDerivedCategoryFactors.inv.app R ≫
        τ.mapDerivedCategory.app (DerivedCategory.Q.obj R) ≫
          H.mapDerivedCategory.map (DerivedCategory.Q.map q) ≫
            (H.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) := by
      rw [NatTrans.mapDerivedCategory_app_Q_obj]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    _ = _ := by rw [← hn]

/-- A noninvertible return transformation gives the actual unit-model homotopy. -/
lemma unitModelMap_homotopy_return [P.IsKProjective]
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q] :
    Nonempty (Homotopy (unitModelMap F G η p q ≫
      (τ.mapHomologicalComplex (.up ℤ)).app R)
        (unitModelMap F H (η ≫ Functor.whiskerLeft F τ) p q)) := by
  apply exists_homotopy_of_Q_map_eq
  apply (cancel_mono (DerivedCategory.Q.map (mappedUnitModelAugmentation F H q))).mp
  rw [Functor.map_comp, Category.assoc, mappedUnitModelAugmentation_return_Q F G H τ q]
  have hη : (η ≫ Functor.whiskerLeft F τ).app X =
      η.app X ≫ τ.app (F.obj X) := rfl
  simp only [unitModelMap_Q, unitModelDerivedMap, hη, Functor.map_comp,
    Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

end ReturnCoefficients

end CategoryTheory.Abelian.Ext
