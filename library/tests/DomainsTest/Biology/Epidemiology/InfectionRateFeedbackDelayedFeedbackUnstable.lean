/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectionRateFeedbackDelayedFeedbackUnstable
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Escape from equilibrium for a feedback delay of two time units -/

namespace DomainsTest.Biology.Epidemiology.InfectionRateFeedbackDelayedFeedbackUnstable

open Set Real
open Domains.Biology.Epidemiology.InfectionRateFeedback
open WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

example : ∃ ε > 0, ∀ η > 0, ∃ φ I : ℝ → ℝ, IsDelayedFeedbackSolution 1 3 2 4 2 φ I ∧
    (∀ s ∈ Icc (-2) 0, |φ s - 6| ≤ η) ∧ ∃ t, 0 ≤ t ∧ ε < |I t - 6| := by
  have h := delayedFeedback_unstable (γ := 1) (R0 := 3) (σ := 2) (lamC := 4) (d := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_lt_four])
  have hE : feedbackEquilibrium 3 2 4 = 6 := by norm_num [feedbackEquilibrium]
  simpa only [hE] using h

end DomainsTest.Biology.Epidemiology.InfectionRateFeedbackDelayedFeedbackUnstable
