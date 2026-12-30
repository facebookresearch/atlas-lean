/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Extend

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f g : ℝ → R3} (hf : SmoothLoop f) (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g 1) :
    ∀ᶠ s : ℝ in 𝓝 0, Carries f (fun t => f t + s • g t) := by
  obtain ⟨U, hu, hk, e⟩ := hf.extend hg hp
  filter_upwards [eventually_isotopy hu hk] with s hs
  obtain ⟨d, hd⟩ := hs
  exact ⟨d, fun t => by rw [hd, e]⟩
