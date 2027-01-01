/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Crossing

open Real Filter Topology
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example {w : Noise} (h : LocalBirths 1 w)
    (hl : Tendsto (fun t ↦ exp (-t) * popSize 1 w t) atTop (𝓝 2)) :
    Tendsto (fun N : ℕ ↦ exp (-hittingTime 1 w N) * N) atTop (𝓝 2) := by
  have hp : Tendsto (fun t ↦ exp (-(1 * t)) * popSize 1 w t) atTop (𝓝 2) := by
    simpa only [one_mul] using hl
  simpa only [one_mul] using (crossing_limit one_pos (by norm_num) h hp).2
