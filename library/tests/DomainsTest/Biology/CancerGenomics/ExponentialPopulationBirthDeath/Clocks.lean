/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Clocks
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Checks for the offspring law and mutation clocks
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- With two children at every split the net growth rate is the full lifetime rate.
example (a : ℝ) : growthRate a (PMF.pure 2) = a := by
  rw [growthRate_binary (by simp [PMF.pure_apply])]
  simp [PMF.pure_apply]

-- At unit mutation rate, the second mutation is the sum of two gaps.
example : ∫ v, exp (-(age 1 v 1)) ∂markLaw = 1 / 4 := by
  have h := laplace_age (ν := 1) zero_lt_one (s := 1) zero_le_one 1
  norm_num at h
  exact h

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
