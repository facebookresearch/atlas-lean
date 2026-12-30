/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.DyadicBounds

/-! # The largest dimension and zero increment -/

open Set Filter Topology MathlibExt.Analysis.BoxKernel

example {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) : h ^ 2 / Real.sqrt (h ^ 3) ≤ Real.sqrt h :=
  scale_le le_rfl hh

example {F : ℝ → ℝ} {z : ℝ} (h0 : F 1 = 0) (hd : ∀ h ∈ Ioc 0 1, F h = F (h / 2))
    (hz : Tendsto F (𝓝[>] 0) (𝓝 z)) : z = 0 := by
  have h := limit_bound (r := 1) (A := 0) (B := 0) ⟨one_pos, le_rfl⟩ le_rfl
    (by simp [h0]) (fun t ht => by rw [hd t ht]; simp) hz
  simpa using h
