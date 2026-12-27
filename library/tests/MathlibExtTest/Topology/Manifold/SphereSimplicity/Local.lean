/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Local

/-! # A subgroup with a nontrivial element in dimension one -/

open MathlibExt.Topology.Manifold.SphereSimplicity OnePoint Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

local instance pairTopology : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced (observes X) inferInstance

example (charts : ∀ p : X, ∃ c : OnePoint ((Fin 0 → ℝ) × ℝ) ≃ₜ X, c ∞ = p)
    (N : Subgroup (X ≃ₜ X)) (hn : ∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N)
    (k : X ≃ₜ X) (hk : k ∈ N) (hne : k ≠ 1) (g : X ≃ₜ X) (hg : g ∈ connectedComponent 1) :
    g ∈ N :=
  component_le_of_charts (IsInducing.induced _) 0 charts N hn k hk hne hg
