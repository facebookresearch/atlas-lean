/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.GridErrors

/-!
# Population increments
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The child bound gives summable errors between consecutive integer observations.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    ∀ᵐ ω ∂noiseLaw u, Summable fun n : ℕ ↦ exp (-(growthRate a u * n)) *
      ((popSize a ω (n + 1) : ℝ) - exp (growthRate a u) * popSize a ω n) := by
  filter_upwards [(controlled_increment ha hu zero_le_one).grid ha hu (growth_pos ha hu hlt)
    one_pos, ae_regular ha one_pos hu] with ω he hw
  simpa only [mul_one, total_living hw] using he

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
