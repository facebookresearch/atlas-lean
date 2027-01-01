/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Paths

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) : coefficient 2 3 (living 2 u).profile = 1 :=
  coefficient_living (by norm_num) (by norm_num) u

example (u : PMF ℕ) (a : ℝ) (ω : Noise) :
    (living a u).value (lifetime a ω []) ω = 0 := by simp [living]
