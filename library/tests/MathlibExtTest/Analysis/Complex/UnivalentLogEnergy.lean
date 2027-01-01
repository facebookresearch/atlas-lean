/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentLogEnergy

open Metric MeasureTheory
open MathlibExt.Analysis.UnivalentClassSShared

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∃ C : ℝ, ∀ R : ℝ, 1 / 2 ≤ R → R < 1 →
      (∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ 1) →
      ∫ z in closedBall (0 : ℂ) R, ‖deriv g z‖ ^ 2 ≤ C := by
  obtain ⟨g, hg, hg0, he⟩ := Complex.exists_log_regularPart hf
  obtain ⟨C, hC⟩ := Complex.exists_log_regularPart_energy_bound hf hg he
  exact ⟨g, hg0, C, fun R hr hr' h => by simpa using hC R 1 hr hr' le_rfl h⟩
