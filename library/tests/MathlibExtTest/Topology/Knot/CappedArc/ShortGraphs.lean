/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.ShortGraphs

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} {s : Scales f} {p : ℝ × ℝ} (h : p ∈ s.pairs)
    (e : p.2 = p.1 + s.δ) (g : ℝ → R3) :
    ∃ H u v, Graphs H u v ∧ (RoundedTo (tour u v) g ↔ RoundedTo (s.capped p) g) := by
  obtain ⟨H, a, b, ha, hb, hg⟩ := Scales.short_graphs h e
  exact ⟨H, _, _, hg, ha.tour_iff hb (Scales.paired h) (Scales.capped_loop h)
    (Scales.capped_rise h) g⟩
