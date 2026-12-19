/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WaveFiniteSpeed

/-!
# Tests for local wave energy
-/

open MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted

example {n : ℕ} (c t₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : waveEnergy c u x₀ t₀ t₀ = 0 := by
  simp [waveEnergy]

open Set Metric
open scoped Laplacian

-- The characteristic cone includes its tip, even though its open spatial slice there is empty.
example {n : ℕ} (hn : 1 ≤ n) {c t₀ : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hw : ∀ x t, 0 < t → iteratedDeriv 2 (fun s => u (x, s)) t =
      c ^ 2 * (Δ (fun y => u (y, t))) x)
    (hdata : ∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) : u (x₀, t₀) = 0 := by
  exact (finite_speed_domain_of_dependence n hn c hc u hu hw x₀ t₀ ht₀).2.2 hdata
    t₀ ⟨ht₀.le, le_rfl⟩ x₀ (by simp)
