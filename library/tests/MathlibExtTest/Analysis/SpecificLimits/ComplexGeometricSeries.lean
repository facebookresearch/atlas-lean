/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecificLimits.ComplexGeometricSeries

/-! Tests for the zero radius and the uniform error bound up to the boundary. -/

open Filter Metric

example : TendstoUniformlyOn (fun n z ↦ ∑ j ∈ Finset.range (n + 1), z ^ j)
    (fun z ↦ 1 / (1 - z)) atTop ({0} : Set ℂ) := by
  simpa only [closedBall_zero] using
    Complex.tendstoUniformlyOn_geom_sum_closedBall le_rfl zero_lt_one

example {ρ ε : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖(∑ j ∈ Finset.range (n + 1), z ^ j) - 1 / (1 - z)‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp
    (Complex.tendstoUniformlyOn_geom_sum_closedBall hρ₀ hρ) ε hε)
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hN n hn z (mem_closedBall_zero_iff.mpr hz)
