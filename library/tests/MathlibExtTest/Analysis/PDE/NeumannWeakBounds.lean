/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannWeakBounds

/-!
# Slice bounds for limits on a ball

Check the transfer of unit bounds to the space-time L∞ class and to squared
spatial integrals, allowing a separate starting index for every test.
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

local notation "Ω" => ball (0 : E 3) 1
local notation "J" => Ioo (0 : ℝ) 1

variable {u : SpaceTimeL2 Ω 1} {f : ℕ → SpaceTimeL2 Ω 1}
  (hw : ∀ w, Tendsto (fun k => ⟪f k, w⟫) atTop (𝓝 ⟪u, w⟫))

include hw in
example (h : ∀ v, ∀ᶠ k in atTop, ∀ᵐ t ∂volume.restrict J,
    |⟪slice (f k) t, v⟫| ≤ mass v) :
    MemLp (⇑u) ∞ ((volume.restrict Ω).prod (volume.restrict J)) := by
  apply memLp_top_of_bound (Lp.aestronglyMeasurable u) 1
  simp only [Real.norm_eq_abs]
  exact ae_le_of_pairings isBounded_ball hw (by simpa using h)

include hw in
example (h : ∀ᶠ k in atTop, ∀ᵐ t ∂volume.restrict J, ‖slice (f k) t‖ ≤ 1) :
    ∀ᵐ t ∂volume.restrict J, ∫ x in Ω, u (x, t) ^ 2 ≤ 1 := by
  filter_upwards [norm_slice_le hw zero_le_one h, slice_ae u] with t ht he
  have hx := pairing he he
  rw [real_inner_self_eq_norm_sq] at hx
  simp only [sq]
  rw [← hx]
  exact pow_le_one₀ (norm_nonneg _) ht
