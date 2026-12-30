/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Characteristic

open Real MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example {u : PMF ℕ} (χ : Characteristic u) (ω : Noise) :
    -coefficient 1 1 χ.profile * exp (-1) = residual 1 1 χ.profile (-1) := by
  simpa [weight, generation] using
    χ.telescope 1 1 (q := 1) zero_le_one 0 (-1) ω (by simp [weight, generation])

example {u : PMF ℕ} (χ : Characteristic u) (hm : offspringMean u = 3)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    (∫ ω, χ.centered 1 2 (-7) ω ∂noiseLaw u) = 0 :=
  χ.centered_integral one_pos (by norm_num) (by rw [hm]; norm_num) (offspring_memLp h3) _
