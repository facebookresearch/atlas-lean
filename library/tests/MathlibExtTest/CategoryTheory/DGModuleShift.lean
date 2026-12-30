/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-! Tests for the shift of a representable and the sign of a degree-one action. -/

open CategoryTheory
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable (k : Type u) [Field k] (C : DGCat k)

example (X : C) :
    let M : DGDerivedModules k C := ⟨⟨dgRepresentable k X⟩, isCofibrantModule_dgRepresentable X⟩
    IsCofibrantModule (dg_module_shift k C M (-1)).module := by
  intro M
  exact (dg_module_shift k C M (-1)).cofibrant

example (M : DGDerivedModules k C) (x y : Cᵒᵖ) (a : DGHom k 1 x y) (r : ℤ) :
    let S := dg_module_shift k C M 1
    (S.module.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v r (r + 1) rfl ≫
        (S.valueIso y).hom.f (r + 1) =
      (S.valueIso x).hom.f r ≫
        (-((M.obj.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v (r + 1) (r + 1 + 1) rfl)) := by
  intro S
  rw [S.action_eq, shiftActionDegree, ← Cochain.shift_v _ 1 r (r + 1) rfl _ _ rfl rfl,
    Cochain.shift_v', mul_one, Int.negOnePow_one, Units.neg_smul, one_smul]
