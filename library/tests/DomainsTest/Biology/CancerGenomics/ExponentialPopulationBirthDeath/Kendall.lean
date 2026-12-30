/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Kendall

/-!
# The population at time zero
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Almost surely, the root is the only individual alive at time zero.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    sizeProb a u 0 1 = 1 := by
  rw [sizeProb_eq_kendall ha hu hlt le_rfl, MathlibExt.Probability.LinearBirthDeath.prob_zero_time]
  simp

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
