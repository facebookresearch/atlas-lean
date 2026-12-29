/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Comparison

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example {f g : ℝ → R3} (hf : SmoothLoop f)
    (hg : ∀ (H : R3 →L[ℝ] ℝ) (x y z : R3), H y = 1 → H z = 0 → z ≠ 0 →
      RoundedTo (fun t : ℝ => x + ((1 - Real.cos (2 * Real.pi * t)) / 2) • y +
        Real.sin (2 * Real.pi * t) • z) g) (hn : ¬ Carries f g) : ¬ UniqueMiddle f :=
  fun hu => hn (hf.compare_ellipses hu g hg)

example {f : ℝ → R3} (hf : SmoothLoop (fun t => f (2 * t))) :
    Function.Periodic f 2 := ((rescale_iff (by norm_num : (0 : ℝ) < 2)).mp hf).2.1
