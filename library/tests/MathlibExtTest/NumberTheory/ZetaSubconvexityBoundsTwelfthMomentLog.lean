/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaSubconvexityBoundsTwelfthMomentLog

open Complex MetaMathlibExt

-- The interval integral is genuine for every finite upper endpoint.
example (T : ℝ) : IntervalIntegrable
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + t * I)‖ ^ 12) MeasureTheory.volume 1 T :=
  ZetaTwelfthMoment.continuous_critical.intervalIntegrable _ _

-- Applying the bound at a doubled height retains the original lower endpoint.
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (∫ t in (1 : ℝ)..2 * T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12) ≤
      C * (2 * T) ^ 2 * Real.log (2 * T) ^ 17 := by
  obtain ⟨C, U, h⟩ := riemannZeta_twelfth_moment_le_log
  exact ⟨C, U / 2, fun T ht ↦ h _ (by linarith)⟩
