/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Grid

/-!
# Common grid limit
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The first mesh agrees with the integer times used to define the limit.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun n : ℕ ↦ scaled a u (living a) n ω) atTop
      (𝓝 (gridLimit a u ω)) := by
  filter_upwards [grid_living ha hu (growth_pos ha hu hlt)] with ω h
  simpa [mesh] using h 0

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
