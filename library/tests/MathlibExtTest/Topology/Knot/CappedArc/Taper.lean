/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Taper

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {H : R3 →L[ℝ] ℝ} {u v : ℝ → R3} (h : Graphs H u v) (g : ℝ → R3)
    (hr : RoundedTo (tour u v) g) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2), RoundedTo (tour (taper d u) (taper d v)) g := by
  obtain ⟨d, hd, he⟩ := h.straighten
  exact ⟨d, hd, (he g).mp hr⟩
