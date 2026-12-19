/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtModelHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom

/-!
# Cochain classes under a source-unit model map

The actual unit map precomposes a mapped shifted morphism. The native
single-functor comparison and the target coefficient map then give a
cocycle in the original category. Homotopy comparison proves boundary
descent, so this construction defines an additive map on cohomology.
All integer degrees use the native shifted-Hom conventions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD tC tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X Y : C} {Z : D} {P : CochainComplex C ℤ} [P.IsKProjective]
  {R : CochainComplex D ℤ}

/-- Apply the actual unit map to a shifted morphism in the second model. -/
def unitModelShiftedHom
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    ShiftedHom R ((CochainComplex.singleFunctor D 0).obj Z) n →+
      ShiftedHom P ((CochainComplex.singleFunctor C 0).obj Y) n where
  toFun f := (ShiftedHom.mk₀ 0 rfl (unitModelMap F G η p q)).comp
    ((f.map (G.mapHomologicalComplex (.up ℤ))).comp
      (ShiftedHom.mk₀ 0 rfl ((G.mapCochainComplexSingleFunctor 0).hom.app Z ≫
        (CochainComplex.singleFunctor C 0).map r)) (zero_add n)) (add_zero n)
  map_zero' := by
    simp only [ShiftedHom.map_zero, ShiftedHom.zero_comp, ShiftedHom.comp_zero]
  map_add' := by
    intro f g
    simp only [ShiftedHom.map_add, ShiftedHom.add_comp, ShiftedHom.comp_add]

/-- The mapped shifted morphism determines the actual original-category cocycle. -/
def unitModelCocycle
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    Cocycle R ((CochainComplex.singleFunctor D 0).obj Z) n →+
      Cocycle P ((CochainComplex.singleFunctor C 0).obj Y) n :=
  (Cocycle.equivHomShift (K := P)
    (L := (CochainComplex.singleFunctor C 0).obj Y) (n := n)).toAddMonoidHom.comp
    ((unitModelShiftedHom F G η p q r n).comp
      (Cocycle.equivHomShift (K := R)
        (L := (CochainComplex.singleFunctor D 0).obj Z) (n := n)).symm.toAddMonoidHom)

/-- The actual cocycle has the specified native shifted-morphism representative. -/
lemma unitModelCocycle_equivHomShift
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : Cocycle R ((CochainComplex.singleFunctor D 0).obj Z) n) :
    Cocycle.equivHomShift.symm (unitModelCocycle F G η p q r n f) =
      unitModelShiftedHom F G η p q r n (Cocycle.equivHomShift.symm f) := by
  change Cocycle.equivHomShift.symm
      (Cocycle.equivHomShift (unitModelShiftedHom F G η p q r n
        (Cocycle.equivHomShift.symm f))) = _
  exact AddEquiv.symm_apply_apply _ _

/-- Equal source classes give equal classes of the actual mapped cocycles. -/
lemma unitModelCocycle_class_congr
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f g : Cocycle R ((CochainComplex.singleFunctor D 0).obj Z) n)
    (h : CohomologyClass.mk f = CohomologyClass.mk g) :
    CohomologyClass.mk (unitModelCocycle F G η p q r n f) =
      CohomologyClass.mk (unitModelCocycle F G η p q r n g) := by
  have hq : (HomotopyCategory.quotient D (.up ℤ)).map
      (Cocycle.equivHomShift.symm f) =
      (HomotopyCategory.quotient D (.up ℤ)).map (Cocycle.equivHomShift.symm g) := by
    simpa only [CohomologyClass.toHom_mk] using congrArg CohomologyClass.toHom h
  let hf := HomotopyCategory.homotopyOfEq
    (Cocycle.equivHomShift.symm f) (Cocycle.equivHomShift.symm g) hq
  let hm := ((G.mapHomotopy hf).compRight
    (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
      ((CochainComplex.singleFunctor D 0).obj Z))).compRight
        (((G.mapCochainComplexSingleFunctor 0).hom.app Z ≫
          (CochainComplex.singleFunctor C 0).map r)⟦n⟧')
  apply (CohomologyClass.toHom_bijective P
    ((CochainComplex.singleFunctor C 0).obj Y) n).injective
  simp only [CohomologyClass.toHom_mk, unitModelCocycle_equivHomShift]
  apply HomotopyCategory.eq_of_homotopy
  simpa only [unitModelShiftedHom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    ShiftedHom.map, Category.assoc] using hm.compLeft (unitModelMap F G η p q)

/-- Boundary descent gives an additive map on the original cohomology quotient. -/
def unitModelClassMap
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    CohomologyClass R ((CochainComplex.singleFunctor D 0).obj Z) n →+
      CohomologyClass P ((CochainComplex.singleFunctor C 0).obj Y) n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom P
      ((CochainComplex.singleFunctor C 0).obj Y) n).comp
        (unitModelCocycle F G η p q r n)) (by
      intro f hf
      change CohomologyClass.mk (unitModelCocycle F G η p q r n f) = 0
      have h : CohomologyClass.mk f =
          CohomologyClass.mk (0 : Cocycle R
            ((CochainComplex.singleFunctor D 0).obj Z) n) := by
        simpa only [CohomologyClass.mk_zero] using
          (CohomologyClass.mk_eq_zero_iff f).2 hf
      simpa only [map_zero, CohomologyClass.mk_zero] using
        unitModelCocycle_class_congr F G η p q r n f 0 h)

/-- A cocycle class maps to the class of its explicit unit-model cocycle. -/
lemma unitModelClassMap_mk
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : Cocycle R ((CochainComplex.singleFunctor D 0).obj Z) n) :
    unitModelClassMap F G η p q r n (CohomologyClass.mk f) =
      CohomologyClass.mk (unitModelCocycle F G η p q r n f) := rfl

private lemma unitModel_single_coefficient_Q (r : G.obj Z ⟶ Y) :
    G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor D 0).obj Z) ≫
        DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app Z ≫
          (CochainComplex.singleFunctor C 0).map r) =
      (G.mapDerivedCategorySingleFunctor 0).hom.app Z ≫
        (DerivedCategory.singleFunctor C 0).map r := by
  rw [Functor.map_comp,
    ← G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
    DerivedCategory.Q_map_single_map]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The shifted representative uses the exact-functor derived comparison. -/
lemma unitModelShiftedHom_Q
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : ShiftedHom R ((CochainComplex.singleFunctor D 0).obj Z) n) :
    (unitModelShiftedHom F G η p q r n f).map DerivedCategory.Q =
      DerivedCategory.Q.map (unitModelMap F G η p q) ≫
        G.mapDerivedCategoryFactors.inv.app R ≫
          (f.map DerivedCategory.Q).map G.mapDerivedCategory ≫
            ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦n⟧' ≫
              ((DerivedCategory.singleFunctor C 0).map r)⟦n⟧' := by
  have ht : (G.mapDerivedCategoryFactors.hom.app
      ((CochainComplex.singleFunctor D 0).obj Z))⟦n⟧' ≫
        (DerivedCategory.Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app Z ≫
          (CochainComplex.singleFunctor C 0).map r))⟦n⟧' =
      ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦n⟧' ≫
        ((DerivedCategory.singleFunctor C 0).map r)⟦n⟧' := by
    rw [← Functor.map_comp, unitModel_single_coefficient_Q G r, Functor.map_comp]
  simp only [unitModelShiftedHom, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  rw [← ShiftedHom.comp_map f (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q,
    ← ShiftedHom.map_naturality_1 f G.mapDerivedCategoryFactors]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    ShiftedHom.comp_map, Category.assoc]
  rw [ht]

/-- The quotient map has the characteristic original derived morphism. -/
lemma unitModelClassMap_toShiftedHom
    (p : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q : R ⟶ (CochainComplex.singleFunctor D 0).obj (F.obj X)) [QuasiIso q]
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (x : CohomologyClass R ((CochainComplex.singleFunctor D 0).obj Z) n) :
    (unitModelClassMap F G η p q r n x).toShiftedHom =
      DerivedCategory.Q.map (unitModelMap F G η p q) ≫
        G.mapDerivedCategoryFactors.inv.app R ≫ x.toShiftedHom.map G.mapDerivedCategory ≫
          ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦n⟧' ≫
            ((DerivedCategory.singleFunctor C 0).map r)⟦n⟧' := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  rw [unitModelClassMap_mk, CohomologyClass.toShiftedHom_mk,
    unitModelCocycle_equivHomShift, unitModelShiftedHom_Q, CohomologyClass.toShiftedHom_mk]

end CategoryTheory.Abelian.Ext
