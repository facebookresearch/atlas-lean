/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Interpolation

open Real Filter Topology MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (χ : Characteristic u) (hm : offspringMean u = 2)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (hχ : χ.RightStep) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ exp (-t) * χ.total 1 t ω) atTop
      (𝓝 (coefficient 1 1 χ.profile * generationLimit 1 1 ω)) := by
  have hg : growthRate 1 u = 1 := by unfold growthRate; rw [hm]; norm_num
  simpa only [hg, one_mul] using χ.real_limit one_pos (by rw [hm]; norm_num) hk hχ
