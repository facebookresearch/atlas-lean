/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Hitting

/-!
# Threshold normalization
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- With the population itself as a count, its ratio to the threshold tends to one.
example {a ν r y : ℝ} {ω : Noise} (hw : Regular a ν ω) (hr : 0 < r) (hy : 0 < y)
    (hl : Tendsto (fun t ↦ exp (-(r * t)) * popSize a ω t) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ (popSize a ω (hittingTime a ω n) : ℝ) / n) atTop (𝓝 1) :=
  hitting_ratio hw hr hy hl (A := fun t ↦ (popSize a ω t : ℝ)) (by simpa using hl)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
