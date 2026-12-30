/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.SecondMoments

/-!
# Discounted grid errors
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Summability controls the discounted term on a grid of any positive step.
example {a d : ℝ} {u : PMF ℕ} {X : ℝ → Noise → ℝ} (h : Controlled a u X) (ha : 0 < a)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) (hd : 0 < d) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun n : ℕ ↦
      exp (-(growthRate a u * (n * d))) * X (n * d) ω) atTop (𝓝 0) :=
  (h.grid ha hu hr hd).mono fun _ hs ↦ hs.tendsto_atTop_zero

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
