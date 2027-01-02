/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Grid

open Real Filter Topology MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (χ : Characteristic u) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun n : ℕ ↦ exp (-(growthRate 1 u * (n * (1 / 2)))) *
      χ.total 1 (n * (1 / 2)) ω) atTop
      (𝓝 (coefficient 1 (growthRate 1 u) χ.profile * generationLimit 1 (growthRate 1 u) ω)) :=
  χ.grid_limit one_pos hm hk (by norm_num)
