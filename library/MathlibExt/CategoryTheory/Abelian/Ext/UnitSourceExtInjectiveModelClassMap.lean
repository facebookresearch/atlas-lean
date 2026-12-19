/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelComparison
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom

/-!
# Cochain classes in the K-injective unit comparison

The actual source unit precomposes the mapped cocycle, and the chosen
target comparison postcomposes it. Native homotopy comparison proves
boundary descent. This gives a cohomology map for arbitrary original X;
the returned target model is not assumed K-injective.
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
  {X Y : C} {Z : D} {I : CochainComplex D ℤ}
  {J : CochainComplex C ℤ} [J.IsKInjective]

/-- Map a shifted morphism through the original unit and actual target comparison. -/
def injectiveUnitModelShiftedHom
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    ShiftedHom ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n →+
      ShiftedHom ((CochainComplex.singleFunctor C 0).obj X) J n where
  toFun f := (ShiftedHom.mk₀ 0 rfl (injectiveUnitSourceMap G F η X)).comp
    ((f.map (G.mapHomologicalComplex (.up ℤ))).comp
      (ShiftedHom.mk₀ 0 rfl (injectiveUnitModelMap G i j r)) (zero_add n)) (add_zero n)
  map_zero' := by
    simp only [ShiftedHom.map_zero, ShiftedHom.zero_comp, ShiftedHom.comp_zero]
  map_add' := by
    intro f g
    simp only [ShiftedHom.map_add, ShiftedHom.add_comp, ShiftedHom.comp_add]

/-- The native shifted-Hom equivalence gives the actual mapped cocycle. -/
def injectiveUnitModelCocycle
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n →+
      Cocycle ((CochainComplex.singleFunctor C 0).obj X) J n :=
  (Cocycle.equivHomShift (K := (CochainComplex.singleFunctor C 0).obj X)
    (L := J) (n := n)).toAddMonoidHom.comp
    ((injectiveUnitModelShiftedHom F G η i j r n).comp
      (Cocycle.equivHomShift (K := (CochainComplex.singleFunctor D 0).obj (F.obj X))
        (L := I) (n := n)).symm.toAddMonoidHom)

/-- The mapped cocycle has its specified actual shifted-morphism representative. -/
lemma injectiveUnitModelCocycle_equivHomShift
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    Cocycle.equivHomShift.symm (injectiveUnitModelCocycle F G η i j r n f) =
      injectiveUnitModelShiftedHom F G η i j r n (Cocycle.equivHomShift.symm f) := by
  change Cocycle.equivHomShift.symm
      (Cocycle.equivHomShift (injectiveUnitModelShiftedHom F G η i j r n
        (Cocycle.equivHomShift.symm f))) = _
  exact AddEquiv.symm_apply_apply _ _

/-- The native homotopy chart proves descent for the actual mapped cocycles. -/
lemma injectiveUnitModelCocycle_class_congr
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f g : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n)
    (h : CohomologyClass.mk f = CohomologyClass.mk g) :
    CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n f) =
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n g) := by
  have hq : (HomotopyCategory.quotient D (.up ℤ)).map (Cocycle.equivHomShift.symm f) =
      (HomotopyCategory.quotient D (.up ℤ)).map (Cocycle.equivHomShift.symm g) := by
    simpa only [CohomologyClass.toHom_mk] using congrArg CohomologyClass.toHom h
  let hf := HomotopyCategory.homotopyOfEq
    (Cocycle.equivHomShift.symm f) (Cocycle.equivHomShift.symm g) hq
  let hm := ((G.mapHomotopy hf).compRight
    (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app I)).compRight
      ((injectiveUnitModelMap G i j r)⟦n⟧')
  apply (CohomologyClass.homAddEquiv (K := (CochainComplex.singleFunctor C 0).obj X)
    (L := J) (n := n)).injective
  change (HomotopyCategory.quotient C (.up ℤ)).map
      (Cocycle.equivHomShift.symm (injectiveUnitModelCocycle F G η i j r n f)) =
    (HomotopyCategory.quotient C (.up ℤ)).map
      (Cocycle.equivHomShift.symm (injectiveUnitModelCocycle F G η i j r n g))
  rw [injectiveUnitModelCocycle_equivHomShift, injectiveUnitModelCocycle_equivHomShift]
  apply HomotopyCategory.eq_of_homotopy
  simpa only [injectiveUnitModelShiftedHom, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀, ShiftedHom.map, Category.assoc] using
      hm.compLeft (injectiveUnitSourceMap G F η X)

/-- Boundary descent defines the additive map in the chosen injective target model. -/
def injectiveUnitModelClassMap
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n →+
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) J n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom ((CochainComplex.singleFunctor C 0).obj X) J n).comp
      (injectiveUnitModelCocycle F G η i j r n)) (by
      intro f hf
      change CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n f) = 0
      have h : CohomologyClass.mk f =
          CohomologyClass.mk (0 : Cocycle
            ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) := by
        simpa only [CohomologyClass.mk_zero] using
          (CohomologyClass.mk_eq_zero_iff f).2 hf
      simpa only [map_zero, CohomologyClass.mk_zero] using
        injectiveUnitModelCocycle_class_congr F G η i j r n f 0 h)

/-- The quotient map reads a cocycle as its actual mapped unit-model class. -/
lemma injectiveUnitModelClassMap_mk
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : Cocycle ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    injectiveUnitModelClassMap F G η i j r n (CohomologyClass.mk f) =
      CohomologyClass.mk (injectiveUnitModelCocycle F G η i j r n f) := rfl

/-- Derived readout uses the original unit and the actual injective comparison. -/
lemma injectiveUnitModelShiftedHom_Q
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (f : ShiftedHom ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    (injectiveUnitModelShiftedHom F G η i j r n f).map DerivedCategory.Q =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) ≫
          (f.map DerivedCategory.Q).map G.mapDerivedCategory ≫
            (G.mapDerivedCategoryFactors.hom.app I)⟦n⟧' ≫
              (DerivedCategory.Q.map (injectiveUnitModelMap G i j r))⟦n⟧' := by
  simp only [injectiveUnitModelShiftedHom, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  rw [← ShiftedHom.comp_map f (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q,
    ← ShiftedHom.map_naturality_1 f G.mapDerivedCategoryFactors]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    ShiftedHom.comp_map, Category.assoc]
  rw [injectiveUnitSourceMap_Q_factor_assoc]

/-- The original derived morphism characterizes the whole injective-model class map. -/
lemma injectiveUnitModelClassMap_toShiftedHom
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I n) :
    (injectiveUnitModelClassMap F G η i j r n x).toShiftedHom =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) ≫
          x.toShiftedHom.map G.mapDerivedCategory ≫
            (G.mapDerivedCategoryFactors.hom.app I)⟦n⟧' ≫
              (DerivedCategory.Q.map (injectiveUnitModelMap G i j r))⟦n⟧' := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  rw [injectiveUnitModelClassMap_mk, CohomologyClass.toShiftedHom_mk,
    injectiveUnitModelCocycle_equivHomShift, injectiveUnitModelShiftedHom_Q,
    CohomologyClass.toShiftedHom_mk]

end CategoryTheory.Abelian.Ext
