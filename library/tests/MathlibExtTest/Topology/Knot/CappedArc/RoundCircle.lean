/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.RoundCircle

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {H : R3 →L[ℝ] ℝ} {y z : R3}
    (hy : H y = 1) (hz : H z = 0) (hn : z ≠ 0) (g : ℝ → R3)
    (h : RoundedTo (tour (side d 0 y z) (side d 0 y (-z))) g) :
    RoundedTo (fun t : ℝ => ((1 - Real.cos (2 * Real.pi * t)) / 2) • y +
      Real.sin (2 * Real.pi * t) • z) g := by
  simpa using (lens_iff hd hy hz hn 0 g).mp h
