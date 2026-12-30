/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Series

open MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (a q : ℝ) (ω : Noise) (h : offspring ω [] = 0) (n : ℕ) :
    weight a q (n + 1) ω = 0 := by simp [weight_succ, h]

example (u : PMF ℕ) (hm : offspringMean u = 3)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    (∫ ω, generationLimit 1 2 ω ∂noiseLaw u) = 1 :=
  (generation_limit one_pos (by norm_num) (by rw [hm]; norm_num) (offspring_memLp h3)).2.2
