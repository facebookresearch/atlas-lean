/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskAutomorphismBounds

open Complex Metric
open MathlibExt.Analysis.UnivalentClassSShared

example (a : ℂ) (ha : ‖a‖ < 1) : diskShift a a = 0 ∧ diskShift (-a) 0 = a := by
  have h : diskShift a a = 0 := by simp [diskShift]
  exact ⟨h, by simpa [h] using diskShift.leftInvOn ha (mem_ball_zero_iff.mpr ha)⟩

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) :
    ∃ F : ℂ → ℂ, IsNormalizedUnivalent F ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ = ‖deriv F z‖ := by
  obtain ⟨F, hF, h⟩ := diskShift.exists_normalization hf (a := 0) (by simp)
  refine ⟨F, hF, fun z hz => ?_⟩
  have he : diskShift 0 = id := by ext w; simp [diskShift]
  simpa [he, hf.2.2.2] using h z hz
