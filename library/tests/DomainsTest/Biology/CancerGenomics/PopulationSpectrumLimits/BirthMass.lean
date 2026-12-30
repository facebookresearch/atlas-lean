/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.BirthMass

open MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (hm : 1 < offspringMean u) :
    ratio 1 (2 * growthRate 1 u) u < 1 := by
  apply (ratio_bounds one_pos hm _).2
  unfold growthRate
  linarith

example (u : PMF ℕ) (hm : 1 < offspringMean u) :
    ratio 1 (growthRate 1 u) u = 1 := by
  have : 0 < offspringMean u := one_pos.trans hm
  simp [ratio, growthRate, this.ne']
