/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.ResidualLife

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (a ν s : ℝ) (ω : Noise) (n : ℕ)
    (h : lifetime a ω [] = mutationAge ν ω [] n) :
    oneMark a ν Set.univ n s ω = 0 := by simp [oneMark, h]

example (a : ℝ) (u : PMF ℕ) (s : ℝ) (j : ℕ) :
    sizeEvent a u {j} s = sizeProb a u s j := rfl
