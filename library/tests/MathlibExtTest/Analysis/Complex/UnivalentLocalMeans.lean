/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentLocalMeans
import Mathlib.Tactic.NormNum

open Metric Set MeasureTheory
open MathlibExt.Analysis.UnivalentClassSShared

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) (S : Set ℂ) (hs : IsCompact S)
    (hS : S ⊆ ball (0 : ℂ) 1) (hM : ∀ z ∈ S, ‖f z‖ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∫ z in S, ‖deriv f z‖ * ‖z‖ ^ m ≤
      K * ((m : ℝ) + 1) ^ ((573 / 1148 : ℝ) - 1) := by
  obtain ⟨K, hK, h⟩ := Complex.exists_local_deriv_moment_bound
  have hd (z : ℂ) (hz : z ∈ S) : ‖z - 0‖ ≤ 4 * (1 - ‖(0 : ℂ)‖) := by
    simpa using (mem_ball_zero_iff.mp (hS hz)).le.trans (by norm_num : (1 : ℝ) ≤ 4)
  refine ⟨K, hK, fun m => ?_⟩
  simpa using h hf (a := 0) (by simp) hs hS hd zero_lt_one (by simp [hf.2.2.2]) hM m
