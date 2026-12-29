/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Arcs

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {u v : ℝ → R3} (h : Paired u v) :
    tour u v 0 = u 0 ∧ tour u v (1 / 2) = v 1 ∧ tour u v 1 = u 0 := by
  rw [tour_left _ _ (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)),
    h.tour_right (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1)]
  norm_num [tour]

example {u v : ℝ → R3} (h : Paired u v) (t : ℝ) : tour u v t ≠ tour u v (t + 1 / 2) :=
  h.simple _ _ (by linarith) (by linarith)
