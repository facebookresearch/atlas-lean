/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring

/-! # The finite isometry formulation of circle squaring -/

open MathlibExt.Geometry.CircleSquaringErdosProblem1124Wanted
open MathlibExt.MeasureTheory.Geometry.BanachTarskiWanted

example : discSquareEquidecomposable := discSquareEquidecomposable_holds

example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : Set (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))),
      S.Finite ∧ Set.BijOn f (Metric.closedBall 0 1)
        {x | ∀ i, 0 ≤ x i ∧ x i ≤ Real.sqrt Real.pi} ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ e ∈ S, f x = e x := by
  exact (finitelyEquidecomposableByIsometries_iff_bijOn
    _ _).mp discSquareEquidecomposable_holds
