/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Tree

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (ω : Noise) (h : offspring ω [] = 4) : [3] ∈ cohort 1 ω ∧ [4] ∉ cohort 1 ω := by
  simp [mem_cohort, IsBorn, h]

example (ω : Noise) (hv : IsBorn ω [5, 3]) (a ν t : ℝ) :
    mutationCount a ν ω t [5, 3] =
      mutationCount a ν (below [5, 3] ω) (t - birthTime a ω [5, 3]) [] :=
  (relative_counts hv a ν t).2
