/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegativeClassMaps

/-!
# Tests for negated relative Calabi–Yau map models

Read off the boundary, null-homotopy and module maps of the constructed negated model, and
combine it with the negation theorem to transport nondegeneracy between a model and its negation.
-/

namespace MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegativeClassMaps

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedger
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

universe u

variable (k : Type u) [Field k] (A B : DGCat k) (S : NegativeTraceSystem k) (f : A ⟶ B)
  (DA : CYCategoryData S A) (DB : CYCategoryData S B) (F : RelativeCYContext S f DA DB)
  (n : ℤ) (a : RelativeNegativeClass S f n) (C : RelativeConeContext F n)
  (M : RelativeCYMapModel F n a C)

example : (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated.boundary =
    -M.boundary :=
  (relative_cy_negative_class_maps k A B S f DA DB F n a C M).boundary_eq

example : (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated.nullhomotopy =
    -M.nullhomotopy :=
  (relative_cy_negative_class_maps k A B S f DA DB F n a C M).nullhomotopy_eq

example : (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated.left =
    negatedModuleMap M.left :=
  (relative_cy_negative_class_maps k A B S f DA DB F n a C M).left_eq

example : (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated.middle =
    negatedModuleMap M.middle :=
  (relative_cy_negative_class_maps k A B S f DA DB F n a C M).middle_eq

example : (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated.right =
    negatedModuleMap M.right :=
  (relative_cy_negative_class_maps k A B S f DA DB F n a C M).right_eq

example : IsRelativeCalabiYau (relative_cy_negative_class_maps k A B S f DA DB F n a C M).negated ↔
    IsRelativeCalabiYau M :=
  relative_cy_negation_nondegeneracy k A B S f DA DB F n a C M
    (relative_cy_negative_class_maps k A B S f DA DB F n a C M)

example {M' N' : RightModule k A} (g : M' ⟶ N') (x : Aᵒᵖ) :
    moduleComponent (negatedModuleMap g) x =
      moduleComponent g x ≫ (MathlibExt.Algebra.Homology.RelativeCyclicGluing.negationIso _).hom :=
  negatedModuleMap_component g x

end MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegativeClassMaps
