/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.SlowDrift

open Finset Filter MathlibExt.NumberTheory.PrimeClosure
open scoped FourierTransform Topology

example (f : ℕ → ℂ) (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n ∈ range N, f n * (𝐞 ((N : ℝ)⁻¹ * n) : ℂ)‖ ≤ ε * N := by
  filter_upwards [slow_modulation f h (B := 1) zero_le_one he, eventually_gt_atTop 0]
    with N hn hp
  have h₁ : (0 : ℝ) < N := by exact_mod_cast hp
  simpa using hn (N : ℝ)⁻¹ (by rw [abs_of_pos (by positivity), inv_mul_cancel₀ h₁.ne'])
