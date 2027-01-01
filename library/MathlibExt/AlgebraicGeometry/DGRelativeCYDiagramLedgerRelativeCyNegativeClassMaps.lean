/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy

/-!
# Negated relative Calabi–Yau map models

For a DG functor over a field with fixed relative cyclic and cone data, every relative
Calabi–Yau map model for a relative negative cyclic class gives a model for the negated class:
its boundary and null-homotopy are negated, and its three vertical module maps are the native
negations of the original ones. Each defining equation of the negated model follows from the
corresponding equation of the original model by linearity.
-/

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.RelativeCyclicGluing

universe u

private theorem component_negated_f {k : Type u} [Field k] {C : DGCat k}
    {M N : RightModule k C} (a : M ⟶ N) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (negatedModuleMap a) x).f r = -(moduleComponent a x).f r := by
  rw [negatedModuleMap_component, negationIso, Preadditive.comp_neg, Category.comp_id,
    HomologicalComplex.neg_f_apply]

private theorem boundaryValue_neg {k : Type u} [Field k] {A B : DGCat k}
    {S : NegativeTraceSystem k} {f : A ⟶ B} {n : ℤ} (a : RelativeNegativeClass S f n)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    relativeBoundaryValue (-a) v = -relativeBoundaryValue a v := by
  have h : ((-a).f (-n)) v = -((a.f (-n)) v) := rfl
  simp only [relativeBoundaryValue, h]
  erw [map_neg, map_neg]

private theorem interiorValue_neg {k : Type u} [Field k] {A B : DGCat k}
    {S : NegativeTraceSystem k} {f : A ⟶ B} {n : ℤ} (a : RelativeNegativeClass S f n)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    relativeInteriorValue (-a) v = -relativeInteriorValue a v := by
  have h : ((-a).f (-n)) v = -((a.f (-n)) v) := rfl
  simp only [relativeInteriorValue, h]
  exact map_neg _ _

namespace WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

/-- The native source-to-sum conversion negates every Y relative-class matrix block. -/
@[nolint defsWithUnderscore]
public noncomputable def relative_cy_negative_class_maps (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (f : A ⟶ B) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (F : RelativeCYContext S f DA DB) (n : ℤ) (a : RelativeNegativeClass S f n)
    (C : RelativeConeContext F n) (M : RelativeCYMapModel F n a C) : NegatedRelativeCYMaps M where
  negated :=
    { boundary := -M.boundary
      boundary_closed := by rw [map_neg, M.boundary_closed, neg_zero]
      boundary_eq := fun v => by
        rw [boundaryValue_neg, map_neg, map_neg, M.boundary_eq v, smul_neg]
      nullhomotopy := -M.nullhomotopy
      nullhomotopy_eq := fun v => by
        rw [interiorValue_neg, boundaryValue_neg, map_neg, map_neg, map_neg, map_neg,
          ← neg_add, M.nullhomotopy_eq v, smul_neg]
      nullhomotopy_boundary := by
        rw [map_neg, M.nullhomotopy_boundary, map_neg, map_neg]
      middle := negatedModuleMap M.middle
      middle_eq := fun x y r => by
        rw [component_negated_f, Preadditive.neg_comp, M.middle_eq x y r]
        simp only [map_neg]
        exact (Cochain.neg_v _ _ _ _).symm
      left := negatedModuleMap M.left
      left_eq := fun x y r => by
        rw [component_negated_f, Preadditive.neg_comp, M.left_eq x y r]
        simp only [map_neg, dgComp_neg]
        erw [Cochain.neg_v, Cochain.neg_v]
        simp only [Preadditive.neg_comp, neg_add]
        erw [Preadditive.neg_comp]
      right := negatedModuleMap M.right
      right_eq := fun x y r => by
        rw [component_negated_f, Preadditive.neg_comp, M.right_eq x y r]
        simp only [map_neg, neg_dgComp]
        erw [Cochain.neg_v, Cochain.neg_v]
        simp only [smul_neg, Preadditive.comp_neg, ← neg_add] }
  boundary_eq := rfl
  nullhomotopy_eq := rfl
  middle_eq := rfl
  left_eq := rfl
  right_eq := rfl

end WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted
