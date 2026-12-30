/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Support

/-! # Translation and dilation on the compactified line -/

open MathlibExt.Topology.Manifold.SphereSimplicity Topology

local instance pairTopology : TopologicalSpace (OnePoint ℝ ≃ₜ OnePoint ℝ) :=
  TopologicalSpace.induced (observes (OnePoint ℝ)) inferInstance

example : plane (Homeomorph.refl (OnePoint ℝ)) (Homeomorph.addLeft 7) ∈
    connectedComponent 1 :=
  bounded_mem_component (IsInducing.induced _) _ _ (D := 7) (by intro x; simp)

example : plane (Homeomorph.refl (OnePoint ℝ)) (Homeomorph.smulOfNeZero (2 : ℝ) (by grind)) ∈
    connectedComponent 1 :=
  dilation_mem_component (IsInducing.induced _) _ _ (by grind)
