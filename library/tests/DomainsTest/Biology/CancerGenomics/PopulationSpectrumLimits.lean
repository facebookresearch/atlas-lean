/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t 1) atTop
        (𝓝 (ν * martingaleLimit a u ω * sfsConstant (growthRate a u) (sizeProb a u) 1)) ∧
      Tendsto (fun N : ℕ ↦ (totalMutations a ν ω (hittingTime a ω N) : ℝ) / N) atTop
        (𝓝 (ν * burdenConstant (growthRate a u) (sizeProb a u))) := by
  filter_upwards [sfs_limits ha hν hm h3] with ω h hs
  exact ⟨(h hs).2.1 1 le_rfl, (h hs).2.2.2.2⟩
