/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.GeodesicExtension

/-!
# Tests for the extension of local geodesics

Local geodesics are continuous, and Lipschitz on intervals; the Lipschitz bound fails on a set of
times with gaps. The extension theorem is applied to inner product spaces in
`MathlibExtTest/Geometry/Manifold/Riemannian/ShortGeodesics.lean`.
-/

open Metric Set
open scoped NNReal

namespace MathlibExtTest.Topology.MetricSpace.GeodesicExtension

-- A local geodesic defined for all times is continuous.
example {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {c : ℝ≥0}
    (h : IsGeodesicOnWithSpeed γ univ c) : Continuous γ :=
  continuousOn_univ.1 h.continuousOn

-- A local geodesic of speed `2` on a bounded interval of times is `2`-Lipschitz.
example {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (h : IsGeodesicOnWithSpeed γ (Ioo 0 1) 2) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : dist (γ s) (γ t) ≤ 2 * |s - t| := by
  simpa using h.dist_le ordConnected_Ioo hs ht

-- On a set of isolated times every curve is a local geodesic of any speed, and the bound fails.
example : ∃ (γ : ℝ → ℝ) (s : Set ℝ), IsGeodesicOnWithSpeed γ s 1 ∧
    ∃ u ∈ s, ∃ v ∈ s, ¬ dist (γ u) (γ v) ≤ (1 : ℝ≥0) * |u - v| := by
  refine ⟨fun t ↦ 2 * t, {0, 1}, isGeodesicOnWithSpeed_iff_dist.2 fun t ht ↦ ⟨1, one_pos, ?_⟩,
    0, by simp, 1, by simp, by norm_num [Real.dist_eq]⟩
  rcases ht with rfl | rfl <;> rintro _ (rfl | rfl) _ (rfl | rfl) h₁ h₂ <;>
    first
    | (norm_num at h₁; done)
    | (norm_num at h₂; done)
    | norm_num

end MathlibExtTest.Topology.MetricSpace.GeodesicExtension
