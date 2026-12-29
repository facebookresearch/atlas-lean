/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Geometry

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

example {f : ℝ → R3} (hf : SmoothLoop f) (a : ℝ) :
    ∃ d : ℝ, 0 < d ∧ 0 < ⟪deriv f a, f (a + d) - f a⟫ := by
  obtain ⟨s⟩ := hf.scales
  exact ⟨s.δ, s.pos, s.chord (by linarith [s.pos]) (by linarith [s.window_pos])
    (by linarith [s.window_pos, s.gap])⟩
