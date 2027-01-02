/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Component

/-! # Joint evaluation for the induced topology -/

open MathlibExt.Topology.Manifold.SphereSimplicity Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

local instance pairTopology : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced (observes X) inferInstance

example : Continuous (fun z : (X ≃ₜ X) × X => z.1.symm z.2) :=
  (joint_eval (IsInducing.induced (observes X))).2

example (N : Subgroup (X ≃ₜ X)) (ho : IsOpen (N : Set (X ≃ₜ X))) :
    connectedComponent 1 ⊆ (N : Set (X ≃ₜ X)) :=
  component_subset (IsInducing.induced (observes X)) N (ho.mem_nhds N.one_mem)
