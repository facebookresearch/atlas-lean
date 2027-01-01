/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.LimitLaw

/-!
# Conditional law in the pure birth case
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The rate is one in the absence of deaths.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (h₀ : u 0 = 0) (h₂ : u 2 = 1) :
    HasLaw (martingaleLimit a u) (expMeasure 1) (noiseLaw u)[|{ω | Survives a ω}] := by
  simpa [h₀] using conditional_law (u := u) ha (by simp [h₀, h₂]) (by simp [h₀, h₂])

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
