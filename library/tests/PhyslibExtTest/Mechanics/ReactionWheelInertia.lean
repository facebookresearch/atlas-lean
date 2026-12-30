/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mechanics.ReactionWheelInertia
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-! # Tests for a reaction-wheel array with repeated axes -/

noncomputable section

open PhyslibExt.Physics Matrix
open scoped Matrix

/-- Three unit-inertia wheels on the first axis, with identity bus inertia. -/
private def parallelWheels : ArrayData 3 where
  enough := le_rfl
  axes _ := ![1, 0, 0]
  unit _ := by simp [dotProduct, Fin.sum_univ_three]
  I _ := 1
  pos _ := one_pos
  total := 1 + ∑ _i : Fin 3, vecMulVec ![1, 0, 0] ![1, 0, 0]
  bus_pos := by
    simp only [one_smul, add_sub_cancel_right]
    exact PosDef.one

-- The three axial contributions must be removed from the locked inertia exactly once.
example : parallelWheels.J = 1 := by
  simp [ArrayData.J, parallelWheels]

-- Absolute axial momentum includes the body rate even when the wheels are locked.
example : parallelWheels.axial ![2, 0, 0] 0 = fun _ => 2 := by
  funext i
  simp [ArrayData.axial, parallelWheels, dotProduct, Fin.sum_univ_three]

-- Opposite relative rotation cancels the body contribution.
example : parallelWheels.axial ![2, 0, 0] (fun _ => -2) = 0 := by
  funext i
  simp [ArrayData.axial, parallelWheels, dotProduct, Fin.sum_univ_three]

-- With zero body rate the two descriptions of total momentum agree on relative spin alone.
example (r : ℝ → Fin 3 → ℝ) (hr : Differentiable ℝ r) (t : ℝ) :
    (parallelWheels.coupledArray (fun _ => 0) r (differentiable_const _) hr (fun _ => 0)
      (fun _ => 1) (by intro s v; simpa using hasDerivAt_const s v)).val t =
        parallelWheels.axis *ᵥ r t := by
  have h := (parallelWheels.coupledArray (fun _ => 0) r (differentiable_const _) hr (fun _ => 0)
    (fun _ => 1) (by intro s v; simpa using hasDerivAt_const s v)).property.2.1 t
  simpa [parallelWheels] using h
