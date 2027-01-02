/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Exits

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} (s : Scales f) (x : ℝ) :
    s.forward x < s.backward (x + s.δ) ∧
      dist (f (s.forward x)) (f x) = dist (f (s.backward x)) (f x) :=
  ⟨s.cuts_lt le_rfl, (s.forward_dist x).trans (s.backward_dist x).symm⟩
