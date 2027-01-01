/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Parameters

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f : ℝ → R3} (hf : Loop f) (hr : LocalRise f) (g : ℝ → R3) :
    RoundedTo (tour (fun t => f (t / 2)) (fun t => f (1 - t / 2))) g ↔ RoundedTo f g :=
  tour_iff hf hr (a := fun t => t / 2) (b := fun t => 1 - t / 2) (by fun_prop) (by fun_prop)
    (fun _ _ _ _ h => by dsimp; linarith) (fun _ _ _ _ h => by dsimp; linarith)
    (by norm_num) (by norm_num) (fun _ _ => rfl) (fun _ _ => rfl) g
