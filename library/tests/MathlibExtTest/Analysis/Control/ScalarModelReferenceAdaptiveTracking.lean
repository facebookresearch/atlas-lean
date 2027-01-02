/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.ScalarModelReferenceAdaptiveTracking

/-!
# Tests for scalar adaptive tracking

A reference may differ from its one-sided limits. Tracking also does not imply parameter
identification: with zero forcing and zero state any constant estimate gives a solution.
-/

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted

-- The reference takes the value one at zero, but its right limit there is zero.
example (θ x₀ m₀ k₀ : ℝ) :
    ∃ x m k : ℝ → ℝ,
      IsScalarMRACSolution θ 1 1 (fun t => if t = 0 then 1 else 0) x₀ m₀ k₀ x m k ∧
      Tendsto (fun t => x t - m t) atTop (𝓝 0) := by
  let r (t : ℝ) : ℝ := if t = 0 then 1 else 0
  have hr (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable r volume 0 T :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht => by
      rw [uIoo_of_le hT] at ht
      simp [r, ht.1.ne']
  obtain ⟨x, m, k, hsol, -, -, hlim⟩ := scalar_model_reference_adaptive_tracking θ 1 1
    one_pos one_pos r hr ⟨1, fun t _ => by by_cases h : t = 0 <;> simp [r, h]⟩ x₀ m₀ k₀
  exact ⟨x, m, k, hsol, hlim⟩

example (θ a g k : ℝ) :
    IsScalarMRACSolution θ a g (fun _ => 0) 0 0 k (fun _ => 0) (fun _ => 0) (fun _ => k) := by
  intro t _
  have hc (v : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => v) 0 t :=
    (LipschitzWith.const v).lipschitzOnWith.absolutelyContinuousOnInterval
  simp [scalarMRACControl, hc, intervalIntegrable_const]
