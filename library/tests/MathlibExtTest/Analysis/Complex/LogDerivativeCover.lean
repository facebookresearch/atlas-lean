/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.LogDerivativeCover
import Mathlib.Tactic.NormNum

open Metric Real

example {R L : ℝ} (hr : 1 / 2 ≤ R) (hr1 : R < 1) (hL : 0 < L) (hl : -log (1 - R) ≤ L) :
    ∃ s : Finset ℂ, (s.card : ℝ) ≤ 1 ∧ ∀ z : ℂ, ‖z‖ ≤ R ^ 2 →
      ∃ a ∈ s, ‖z - a‖ ≤ 4 * (1 - ‖a‖) := by
  obtain ⟨s, hs, _, h⟩ := Complex.exists_log_derivative_cover
    (differentiableOn_const (0 : ℂ)) zero_lt_one (by
      intro z hz
      simp only [deriv_const, norm_zero]
      exact div_nonneg zero_le_one (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le) hr hr1 hL hl
  refine ⟨s, by simpa using hs, fun z hz => ?_⟩
  obtain ⟨a, ha, hd, _⟩ := h z hz
  exact ⟨a, ha, hd⟩
