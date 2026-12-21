/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.EulerForwardAdLIF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # Half-decay examples for the Euler-forward adaptive LIF update -/

open Domains.Biology.Neuroscience.EulerForwardAdLIF Real Set

-- Equal unit time constants and a step of log 2 give the open stability interval (-1, 3).
example (a : ℝ) :
    (∀ z ∈ spectrum ℂ ((!![(1 / 2 : ℝ), -(1 / 2); a * (1 / 2), 1 / 2]).map
      (algebraMap ℝ ℂ)), ‖z‖ < 1) ↔ a ∈ Ioo (-1) 3 := by
  have h := (stability_and_frequency_ceiling (log 2) 1 1 (log_pos (by norm_num))
    one_pos one_pos).2.1 a
  norm_num [exp_neg, exp_log, one_div] at h ⊢
  exact h

-- At the upper endpoint the spectral radius is exactly one.
example : (spectralRadius ℂ ((!![(1 / 2 : ℝ), -(1 / 2); 3 / 2, 1 / 2]).map
    (algebraMap ℝ ℂ))).toReal = 1 := by
  have h := (stability_and_frequency_ceiling (log 2) 1 1 (log_pos (by norm_num))
    one_pos one_pos).2.2.2.1 3
  norm_num [exp_neg, exp_log, one_div] at h ⊢
  exact h.2.2
