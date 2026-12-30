/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Constants

/-!
# Pure birth burden coefficient
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (h₀ : u 0 = 0) (h₂ : u 2 = 1) :
    coefficient a u (markToll a ν (0 < ·)) = ν / a := by
  have hu : u 0 + u 2 = 1 := by simp [h₀, h₂]
  rw [burden_coefficient ha hν hu (by simp [h₀, h₂]), growthRate_binary hu]
  simp [h₀, h₂, bdBurdenConstant_zero]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
