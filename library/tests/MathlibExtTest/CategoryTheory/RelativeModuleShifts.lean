/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.CategoryTheory.RelativeModuleShifts

/-!
# The odd action on a module shifted by minus one
-/

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.RelativeModuleShifts
open CochainComplex.HomComplex

universe u

example {k : Type u} [Field k] {C : DGCat k} (M : RightModule k C)
    {x y : Cᵒᵖ} (a : DGHom k 1 x y) (r : ℤ) :
    ((regrade M (-1)).toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v r (r + 1) rfl =
      -(M.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v
        (r + -1) (r + 1 + -1) (by omega) := by
  rw [regrade_action, mul_one, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
