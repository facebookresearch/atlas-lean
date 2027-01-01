/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.ScottishBook29

/-! # The normal subgroup dichotomy with the induced topology -/

namespace MathlibExt.Topology.Manifold.ScottishBook29Wanted

attribute [local instance] homeomorphTopologicalSpace

example :
    ∀ (n : ℕ), n ≠ 4 →
      ∀ (N : Subgroup (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))),
      (∀ h ∈ N, h ∈ connectedComponent 1) →
      (∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N) →
      N = ⊥ ∨ ∀ h, h ∈ connectedComponent 1 → h ∈ N :=
  identity_component_of_sphere_homeomorphism_group_simple

end MathlibExt.Topology.Manifold.ScottishBook29Wanted
