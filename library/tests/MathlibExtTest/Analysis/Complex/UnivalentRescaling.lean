/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentRescaling
import Mathlib.Tactic.NormNum

open Metric MeasureTheory Real
open MathlibExt.Analysis.UnivalentClassSShared

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ AnalyticOnNhd ℂ (fun z : ℂ => g (((1 / 2 : ℝ) : ℂ) * z))
      (closedBall 0 1) := by
  obtain ⟨g, hg, hg0, he⟩ := Complex.exists_log_regularPart hf
  obtain ⟨_, h⟩ := Complex.exists_dilated_energy_bound hf hg hg0 he
  exact ⟨g, hg0, (h (1 / 2) le_rfl (by norm_num)).1⟩
