/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.LimitTransform

/-!
# Conditional transform at zero
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- At zero discount the conditional mass is one.
example {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    (∫ _ : Noise, (1 : ℝ) ∂(noiseLaw u)[|{ω | Survives a ω}]) = 1 := by
  simpa only [zero_mul, neg_zero, exp_zero, add_zero, div_self (survival_pos hlt).ne'] using
    conditional_transform ha hu hlt (le_refl 0)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
