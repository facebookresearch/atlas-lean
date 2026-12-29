/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Lens

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {u v : ℝ → R3} {H : R3 →L[ℝ] ℝ} (h : Graphs H u v) :
    ∃ z : R3, H z = 0 ∧ z ≠ 0 := by
  obtain ⟨_, _, z, hz, hn, _⟩ := h.lens
  exact ⟨z, hz, hn⟩
