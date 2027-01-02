/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Generations

open MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (V : ℝ → Noise → ℝ) (s : ℝ) (w : ℕ → Noise) : childSum V s 0 w = 0 := by
  simp [childSum]

example (V : ℝ → Noise → ℝ) (s : ℝ) (u : PMF ℕ) (hm : Measurable (V s))
    (h : MemLp (V s) 2 (noiseLaw u)) (hz : (∫ ω, V s ω ∂noiseLaw u) = 0) :
    (∫ w, (childSum V s 3 w) ^ 2 ∂forestLaw u) = 3 * ∫ ω, (V s ω) ^ 2 ∂noiseLaw u := by
  simpa using (second_childSum hm h hz 3).2
