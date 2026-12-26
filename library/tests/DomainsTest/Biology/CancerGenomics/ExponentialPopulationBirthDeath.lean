/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

/-!
# Public birth–death limits
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The result includes both the conditional law and the hitting-time spectrum.
example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hlt : u 0 < u 2) :
    HasLaw (martingaleLimit a u) (expMeasure (1 - (u 0).toReal / (u 2).toReal))
      (noiseLaw u)[|{ω | Survives a ω}] ∧
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun n : ℕ ↦ (sfs a ν ω (hittingTime a ω n) 1 : ℝ) / n) atTop
        (𝓝 (ν * (1 - (u 0).toReal / (u 2).toReal) / growthRate a u *
          bdSfsConstant ((u 0).toReal / (u 2).toReal) 1)) := by
  have h := WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted.birthDeath_limits
    ha hν hu hlt
  exact ⟨h.2.1, h.2.2.mono fun _ hw hs ↦ ((hw hs).1 1 le_rfl).2⟩

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
