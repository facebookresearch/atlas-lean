/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Means

/-!
# Checks for the population and spectrum means
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) :
    (∫ ω, (popSize a ω 0 : ℝ) ∂noiseLaw u) = 1 := by
  have he := avg_total_living ha hu le_rfl
  rw [mul_zero, exp_zero] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_regular ha one_pos hu] with ω hw
  exact (total_living hw 0).symm

example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hlt : u 0 < u 2) (j : ℕ) :
    ∃ B : ℝ, ∀ t ≥ 0, |avg u (total a (markToll a ν (· = j))) t -
      coefficient a u (markToll a ν (· = j)) * exp (growthRate a u * t)| ≤ B :=
  (isToll_markToll ..).mean_error ha hν hu (growth_pos ha hu hlt)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
