/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.SmallMap

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example : ∀ᶠ s : ℝ in 𝓝 0, ∃ h : AmbientIsotopy, ∀ x : R3, h.H 1 x = x + s • (0 : R3) := by
  exact eventually_isotopy (U := fun _ => 0) contDiff_const
    (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl))
