/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Interpolation

/-!
# Real-time limits
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Recover the specified limUnder from population convergence.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    ∀ᵐ ω ∂noiseLaw u, martingaleLimit a u ω = gridLimit a u ω := by
  filter_upwards [living_limit ha hu (growth_pos ha hu hlt), ae_regular ha one_pos hu]
    with ω h hw
  simp only [scaled, total_living hw] at h
  exact h.limUnder_eq

-- A fixed clone size gives a nonmonotone characteristic.
example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hlt : u 0 < u 2) (j : ℕ) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t j)
      atTop (𝓝 (coefficient a u (markToll a ν (· = j)) * gridLimit a u ω)) := by
  filter_upwards [(isToll_markToll a ν (· = j)).real_limit (rightStep_markToll a ν (· = j))
    ha hν hu (growth_pos ha hu hlt), ae_regular ha hν hu] with ω h hw
  simp only [scaled, total_markToll hw hν] at h
  exact h

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
