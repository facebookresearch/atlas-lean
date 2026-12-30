/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Frames

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example : ∀ x : ℝ, 0 < x → x < 1 →
    (!₂[Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x), 0] : R3) ≠ !₂[1, 0, 0] := by
  intro x hx h
  simpa using (circle_smooth.simple 0 x hx (by simpa using h)).symm
