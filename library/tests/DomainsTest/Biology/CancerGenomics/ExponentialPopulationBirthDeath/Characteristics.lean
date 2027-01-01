/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Characteristics

/-!
# Checks for the splitting identity
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- The realized root can be childless even when its potential subtrees are large.
example {a ν t : ℝ} {ω : Noise} (h : Good a ν ω) (ht : 0 ≤ t) (ho : offspring ω [] = 0)
    (χ : ℝ → Noise → ℝ) : total a χ t ω = χ t ω := by
  rw [total_split h χ ht]
  simp [ho]

-- Even with two children neither subtree contributes before the split.
example {a ν t : ℝ} {ω : Noise} (ha : 0 < a) (h : Good a ν ω) (ht : 0 ≤ t)
    (hl : t < lifetime a ω []) (χ : ℝ → Noise → ℝ) : total a χ t ω = χ t ω := by
  simp [total_split h χ ht, total_of_neg ha χ _ (sub_neg.mpr hl)]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
