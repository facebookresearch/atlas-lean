/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.AdhesionAveraging

/-! # Zero extension and nonpositive radius for the adhesion averaging operator -/

open KineticAdhesion MeasureTheory Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- Only the values of the field on `Ω` enter the operator.
example {d : ℕ} (Ω : Set (E d)) (r : ℝ) (F : ℝ → ℝ) (w : E d → E d) (x : E d) :
    averagingOperator Ω r F (Ω.indicator w) x = averagingOperator Ω r F w x := by
  simp [averagingOperator, Set.indicator_indicator]

-- The sensing ball is empty for a nonpositive radius, so the operator vanishes.
example {d : ℕ} (Ω : Set (E d)) {r : ℝ} (hr : r ≤ 0) (F : ℝ → ℝ) (w : E d → E d) (x : E d) :
    averagingOperator Ω r F w x = 0 := by
  simp [averagingOperator, ball_eq_empty.mpr hr]
