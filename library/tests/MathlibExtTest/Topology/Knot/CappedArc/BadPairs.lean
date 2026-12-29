/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.BadPairs

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} (s : Scales f) (hm : ∀ x, ‖f x‖ ≤ ‖f 0‖) (hu : UniqueMiddle f) :
    ∃ a b, s.Good a b ∧ b = a + (1 - s.δ) := by
  obtain ⟨a, b, h, e, _⟩ := s.reach_long hm hu (fun _ => True) (by simp) (by simp)
  exact ⟨a, b, h, e⟩
