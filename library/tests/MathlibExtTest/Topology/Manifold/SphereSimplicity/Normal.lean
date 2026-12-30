/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Normal

/-! # Normality and a map fixing a neighborhood of infinity -/

open MathlibExt.Topology.Manifold.SphereSimplicity OnePoint Filter Topology

private abbrev S := OnePoint (ℝ × ℝ)

local instance pairTopology : TopologicalSpace (S ≃ₜ S) :=
  TopologicalSpace.induced (observes S) inferInstance

example (N : Subgroup (S ≃ₜ S))
    (hn : ∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N)
    (k : S ≃ₜ S) (hk : k ∈ N) (hne : k ≠ 1)
    (g : S ≃ₜ S) (hg : ∀ᶠ x in 𝓝 ∞, g x = x) : g ∈ N :=
  fixed_near_mem (IsInducing.induced _) N hn (Homeomorph.refl _) k hk hne g hg
