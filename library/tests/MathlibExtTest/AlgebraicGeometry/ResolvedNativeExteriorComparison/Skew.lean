/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew

open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.DGSource
open CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {o : C}
    {T : DerivedTensorModel C o} {unit : DGDerivedModules k C}
    {unit_eq : unit.obj = regularModule C o} {B : CoherenceModel C o T unit unit_eq}
    {P : DGDerivedModules k C}
    [Algebra ℚ k] (E : ModuleExteriorSquare C o T unit unit_eq B P)

example (i : ℤ) :
    HomologicalComplex.homologyMap (Skew.inc E) i ≫
      HomologicalComplex.homologyMap (Skew.proj E) i = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, (Skew.sectionHomotopy E).homologyMap_eq,
    HomologicalComplex.homologyMap_id]
