/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectionRateFeedbackStability
import Mathlib.Analysis.Real.Pi.Bounds

/-! Regression test for stability beyond the short-delay contraction bound. -/

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback
open WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

-- Here `γ d = 3/2` lies between `√5 - 1` and `π/2`, and the equilibrium is `4`.
example (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDelayedFeedbackSolution (3 / 4) 2 3 6 2 φ I →
      (∀ s ∈ Icc (-2) 0, |φ s - 4| ≤ η) →
      (∀ t, -2 ≤ t → |I t - 4| ≤ ε) ∧ Tendsto I atTop (𝓝 4) := by
  have hE : feedbackEquilibrium 2 3 6 = 4 := by norm_num [feedbackEquilibrium]
  simpa only [hE] using delayedFeedback_locallyStable
    (γ := 3 / 4) (R0 := 2) (σ := 3) (lamC := 6) (d := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_three]) ε hε
