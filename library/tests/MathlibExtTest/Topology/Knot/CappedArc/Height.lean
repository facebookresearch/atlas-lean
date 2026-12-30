/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Height

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} {s : Scales f} {p : ℝ × ℝ} (h : p ∈ s.pairs) :
    IsCompact (s.closing p '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (Scales.closing_cont h)
