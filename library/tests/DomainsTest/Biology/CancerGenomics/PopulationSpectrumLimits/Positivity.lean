/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Positivity

open MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) (hr : growthRate 1 u = 2) :
    ∀ᵐ ω ∂noiseLaw u, Survives 1 ω → 0 < generationLimit 1 2 ω := by
  rw [← hr]
  exact positive_on_survival one_pos hm (offspring_memLp h3)
