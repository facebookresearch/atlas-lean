/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.SignedRadialShells
import Mathlib.Tactic.NormNum

/-! # Tests for signed planar shells -/

open MeasureTheory Metric

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The sign reverses the difference for a single negatively weighted shell. -/
example : ∀ᵐ x : E ∂volume,
    -(Set.Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) ‖x‖ =
      (closedBall 0 1).indicator (fun _ => (1 : ℝ)) x -
        (closedBall 0 2).indicator (fun _ => (1 : ℝ)) x := by
  simpa using signed_radial_shells_ae_eq_sum_sub_closedBall (d := 2) (n := 1)
    le_rfl le_rfl (fun _ => 1) (fun _ => 2) (fun _ => -1) (by simp) (by norm_num)
    (by simp) (fun i j h => (h (Subsingleton.elim i j)).elim)

/-- At the inner radius the shell contains the point but the ball difference is zero. -/
example :
    let x : E := EuclideanSpace.single 0 1
    (Set.Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) ‖x‖ ≠
      (closedBall 0 2).indicator (fun _ => (1 : ℝ)) x -
        (closedBall 0 1).indicator (fun _ => (1 : ℝ)) x := by
  classical
  norm_num [Set.indicator_apply, mem_closedBall, EuclideanSpace.single]

/-- At the outer radius the closed ball difference still includes the point. -/
example :
    let x : E := EuclideanSpace.single 0 2
    (closedBall 0 2).indicator (fun _ => (1 : ℝ)) x -
      (closedBall 0 1).indicator (fun _ => (1 : ℝ)) x = 1 := by
  classical
  norm_num [Set.indicator_apply, mem_closedBall, EuclideanSpace.single]
