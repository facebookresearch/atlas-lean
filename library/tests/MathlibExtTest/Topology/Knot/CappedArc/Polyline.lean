/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Polyline

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example (a b c d : R3) : poly a b c d (1 / 3) = b ∧ poly a b c d (2 / 3) = c := by
  rw [poly.middle _ _ _ _ (by norm_num : (1 / 3 : ℝ) ∈ Icc (1 / 3) (2 / 3)),
    poly.middle _ _ _ _ (by norm_num : (2 / 3 : ℝ) ∈ Icc (1 / 3) (2 / 3))]
  norm_num
