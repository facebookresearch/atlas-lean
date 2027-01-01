/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Lp.NearestPointFailures

open Metric Set

-- Real `ℓ²`: some closed set misses its distance from some point.
example : ∃ U : Set (lp (fun _ : ℕ ↦ ℝ) 2), U.Nonempty ∧ IsClosed U ∧
    ∃ a, ¬ ∃ b ∈ U, ‖a - b‖ = infDist a U :=
  NearestPointFailures.exists_isClosed_not_exists_nearest ℝ

-- Complex `ℓ²`, the other scalar field allowed by the exercise.
example : ∃ U : Set (lp (fun _ : ℕ ↦ ℂ) 2), U.Nonempty ∧ IsClosed U ∧
    ∃ a, ¬ ∃ b ∈ U, ‖a - b‖ = infDist a U :=
  NearestPointFailures.exists_isClosed_not_exists_nearest ℂ

-- For the max norm, the nearest points are not unique: two distinct ones exist.
example : ∃ U : Set (ℝ × ℝ), IsClosed U ∧ Convex ℝ U ∧ ∃ z, ∃ w₁ ∈ U, ∃ w₂ ∈ U, w₁ ≠ w₂ ∧
    ‖z - w₁‖ = infDist z U ∧ ‖z - w₂‖ = infDist z U := by
  obtain ⟨U, hc, hv, z, hinf⟩ := NearestPointFailures.exists_isClosed_convex_infinite_nearest
  obtain ⟨w₁, h₁, w₂, h₂, hne⟩ := hinf.nontrivial
  exact ⟨U, hc, hv, z, w₁, h₁.1, w₂, h₂.1, hne, h₁.2, h₂.2⟩
