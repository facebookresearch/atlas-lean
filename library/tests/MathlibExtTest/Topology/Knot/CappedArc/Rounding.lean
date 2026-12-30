/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Rounding

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.CappedArc
open Set Filter Topology
open scoped ContDiff

example (f : ℝ → R3) (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n => rounding n f t) atTop (𝓝 (f t)) :=
  tendsto_rounding tendsto_id tendsto_const_nhds fun _ h => hf.continuousAt.tendsto.comp h

example (f : ℝ → R3) (L : R3 →L[ℝ] ℝ) (h : StrictMono (L ∘ f)) :
    ∀ᶠ n in atTop, 0 < L (deriv (rounding n f) 0) :=
  positive_rounding tendsto_id tendsto_const_nhds univ_mem
    (Eventually.of_forall fun _ => h.strictMonoOn _)
