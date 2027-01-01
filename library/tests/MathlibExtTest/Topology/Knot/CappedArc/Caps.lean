/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Caps

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} (s : Scales f) (g : ℝ → R3) (p : ℝ × ℝ) (h : p ∈ s.pairs) :
    ∀ᶠ q in 𝓝[s.pairs] p, RoundedTo (s.capped q) g ↔ RoundedTo (s.capped p) g :=
  (s.family.projects h).stable g

example {f : ℝ → R3} (s : Scales f) (p : ℝ × ℝ) (h : p ∈ s.pairs) :
    s.capped p 0 ≠ s.capped p (1 / 2) :=
  (Scales.capped_loop h).simple _ _ (by norm_num) (by norm_num)
