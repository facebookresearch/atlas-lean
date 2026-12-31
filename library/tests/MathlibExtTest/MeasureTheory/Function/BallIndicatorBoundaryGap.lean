/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.BallIndicatorBoundaryGap
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted
open WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted

namespace MathlibExtTest.MeasureTheory.Function.BallIndicatorBoundaryGap

-- The sphere is nonempty and the uniform average bound holds for arbitrary `n ≥ 1` and `R > 0`.
example {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ x ∈ Metric.sphere (0 : Rn n) R,
      (∀ r : ℝ, 0 < r →
        volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
          volume.real (Metric.ball x r) ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) := by
  refine ⟨EuclideanSpace.single ⟨0, hn⟩ R, ?_, ?_⟩
  · simp [abs_of_pos hR]
  · intro r hr
    exact (ballIndicator_boundaryGap hn hR).2.1 _
      (by simp [abs_of_pos hR]) r hr

-- For `n = 1` and `R = 2`, the uniform average bound on the sphere is at most `1/2`.
example (x : Rn 1) (hx : x ∈ Metric.sphere (0 : Rn 1) 2) (r : ℝ) (hr : 0 < r) :
    volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn 1) 2) /
      volume.real (Metric.ball x r) ≤ (1 : ℝ) / 2 := by
  have h := (ballIndicator_boundaryGap (n := 1) le_rfl (R := 2) (by norm_num)).2.1 x hx r hr
  norm_num at h
  exact h

-- For `n = 3` and `R = 1`, the uniform average bound on the sphere is at most `7/8`.
example (x : Rn 3) (hx : x ∈ Metric.sphere (0 : Rn 3) 1) (r : ℝ) (hr : 0 < r) :
    volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn 3) 1) /
      volume.real (Metric.ball x r) ≤ (7 : ℝ) / 8 := by
  have h := (ballIndicator_boundaryGap (n := 3) (by norm_num) (R := 1) one_pos).2.1 x hx r hr
  norm_num at h
  exact h

-- The theorem delivers the exact interior equality, sphere bound, and discontinuity witness
-- via a single function `M`.
example {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ M : Rn n → ℝ,
      (∀ x ∈ Metric.ball (0 : Rn n) R, M x = 1) ∧
      (∀ x ∈ Metric.sphere (0 : Rn n) R, M x ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) ∧
      ∀ x ∈ Metric.sphere (0 : Rn n) R, ¬ ContinuousAt M x := by
  have h := ballIndicator_boundaryGap hn hR
  exact ⟨_, h.1, h.2.2.1, h.2.2.2⟩

end MathlibExtTest.MeasureTheory.Function.BallIndicatorBoundaryGap
