/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Extinction

/-!
# The pure birth case
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Without deaths the extinction probability vanishes.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (h₀ : u 0 = 0) (h₂ : u 2 = 1) :
    (noiseLaw u).real {ω | ¬Survives a ω} = 0 := by
  rw [extinction ha (by simp [h₀, h₂]) (by simp [h₀, h₂])]
  simp [h₀]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
