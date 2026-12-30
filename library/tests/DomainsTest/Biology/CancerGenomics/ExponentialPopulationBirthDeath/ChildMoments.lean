/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.ChildMoments

/-!
# Checks at the split time
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Both children contribute at the instant of a binary split.
example (a : ℝ) (ω : Noise) (ho : offspring ω [] = 2) (X : ℝ → Noise → ℝ) :
    children a X (lifetime a ω []) ω = X 0 (subtree [0] ω) + X 0 (subtree [1] ω) := by
  simp [children, ho]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
