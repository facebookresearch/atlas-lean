/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EllipsoidBallTransfer
import Mathlib.Tactic.NormNum

/-! # Tests for the affine transfer of an ellipsoid approximation to a ball -/

open MeasureTheory Cslib.MachineLearning.DepthSeparation
open scoped RealInnerProductSpace

-- Doubling the unit ball in the plane: the error of a one-unit network on the ball of radius 2
-- against `ρ` equals the error of the rescaled network on the unit ball against `4 ρ(2x)`.
example (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (hρc : Continuous ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (σ : ℝ → ℝ) (hσ : Measurable σ) (a β : Fin 1 → ℝ)
    (u : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ∫ y, (∑ j, a j * σ (⟪u j, (1 / 2 : ℝ) • y⟫ + β j) -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).indicator 1 y) ^ 2 * ρ y =
      ∫ x, (∑ j, a j * σ (⟪u j, x⟫ + β j) -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1 x) ^ 2 *
        (4 * ρ ((2 : ℝ) • x)) := by
  have h := (ellipsoid_to_ball_approximation_transfer le_rfl le_rfl
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) 0 one_pos two_pos ρ hρc hρ0 hρ1 σ hσ le_rfl le_rfl
    a β u).2.2.2
  convert h using 3 with y x
  · simp
  · simp [Metric.closedBall, Set.indicator]
    norm_num
