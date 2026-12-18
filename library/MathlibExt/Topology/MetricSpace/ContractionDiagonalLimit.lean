/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Limits at `0⁺` through a uniformly contracting family

Let `u n : ℝ → X` be continuous at `0` with `u n 0 = x n → x₀`, `u n t → v t` for `t > 0`, and
`dist (u n t) (u m t) ≤ dist (x n) (x m)` for `t ≥ 0`. Then `v t → x₀` as `t → 0⁺`.

## Main declarations

* `tendsto_nhdsWithin_Ioi_of_tendsto_of_dist_le`
-/

@[expose] public section

open Filter Set Topology

/-- If `u n 0 = x n → x₀`, each `u n` is continuous at `0`, `u n t → v t` for `t > 0`, and
`dist (u n t) (u m t) ≤ dist (x n) (x m)` for `t ≥ 0`, then `v t → x₀` as `t → 0⁺`. -/
theorem tendsto_nhdsWithin_Ioi_of_tendsto_of_dist_le
    {X : Type*} [PseudoMetricSpace X]
    (u : ℕ → ℝ → X) (v : ℝ → X)
    (x : ℕ → X) (x₀ : X)
    (hu0 : ∀ n, u n 0 = x n)
    (hcont : ∀ n, ContinuousAt (u n) 0)
    (hx : Tendsto x atTop (𝓝 x₀))
    (hu : ∀ t, t > 0 → Tendsto (fun n => u n t) atTop (𝓝 (v t)))
    (hcontract : ∀ n m t, 0 ≤ t →
      dist (u n t) (u m t) ≤ dist (x n) (x m)) :
    Tendsto v (nhdsWithin 0 (Ioi 0)) (𝓝 x₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx_event : ∀ᶠ n in atTop, ε / 8 > dist (x n) x₀ :=
    (Metric.tendsto_nhds.mp hx) (ε / 8) (by positivity)
  obtain ⟨n, hn⟩ := hx_event.exists
  have hnu : Tendsto (u n) (nhdsWithin 0 (Ioi 0)) (𝓝 (x n)) := by
    rw [← hu0 n]
    exact (hcont n).mono_left inf_le_left
  have hnu_event :
      ∀ᶠ t in nhdsWithin 0 (Ioi 0), ε / 8 > dist (u n t) (x n) :=
    (Metric.tendsto_nhds.mp hnu) (ε / 8) (by positivity)
  filter_upwards [hnu_event, self_mem_nhdsWithin] with t hnt ht
  have hut_event : ∀ᶠ m in atTop, ε / 8 > dist (u m t) (v t) :=
    (Metric.tendsto_nhds.mp (hu t ht)) (ε / 8) (by positivity)
  obtain ⟨m, hmuv, hmx⟩ := (hut_event.and hx_event).exists
  have hvm : ε / 8 > dist (v t) (u m t) := by
    rw [dist_comm]
    exact hmuv
  have hnx : ε / 8 > dist x₀ (x n) := by
    rw [dist_comm]
    exact hn
  have hc := hcontract m n t (le_of_lt ht)
  have htri1 := dist_triangle (v t) (u m t) x₀
  have htri2 := dist_triangle (u m t) (u n t) x₀
  have htri3 := dist_triangle (u n t) (x n) x₀
  have htri4 := dist_triangle (x m) x₀ (x n)
  nlinarith
