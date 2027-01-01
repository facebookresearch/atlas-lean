/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.LongEdge

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} {s : Scales f} {p : ℝ × ℝ} (h : p ∈ s.pairs)
    (e : p.2 = p.1 + 1 - s.δ) {g : ℝ → R3} (hc : RoundedTo (s.capped p) g) :
    Carries f g :=
  (s.loop.roundedTo_iff g).mp ((Scales.long_edge h e g).mp hc)
