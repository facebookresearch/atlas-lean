/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Oscillation

open Filter Topology
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (χ : Characteristic u) (ω : Noise) (s : ℝ)
    (h : ∀ x, ∀ᶠ t in 𝓝[≥] x, χ.value t ω = χ.value x ω) :
    |χ.value (s - 1) ω - χ.value s ω| ≤ (χ.oscillation 0).value s ω :=
  χ.le_oscillation h 0 s 1 zero_le_one (by simp [width])

example (u : PMF ℕ) (χ : Characteristic u) (h : χ.RightStep) :
    Tendsto (fun n ↦ coefficient 1 2 (χ.oscillation n).profile) atTop (𝓝 0) :=
  χ.coefficient_oscillation h 1 (by norm_num)
