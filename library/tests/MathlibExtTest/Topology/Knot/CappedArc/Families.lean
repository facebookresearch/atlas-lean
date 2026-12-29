/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Families

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example (f : ℝ → R3) (hf : SmoothLoop f) : RoundedTo f f :=
  (hf.roundedTo_iff f).mpr ⟨AmbientIsotopy.id, fun _ => rfl⟩

example (f g : ℝ → R3) (h : Loop f) (hr : LocalRise f) (a : ℝ) :
    RoundedTo (fun t => f (t + a)) g ↔ RoundedTo f g :=
  h.roundedTo_comp hr (r := fun t => t + a) (by fun_prop) (fun _ _ e => add_lt_add_left e a)
    (fun _ => by ring) g
