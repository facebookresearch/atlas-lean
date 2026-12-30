/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Oscillation

/-!
# Constant contributions
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- A constant contribution incurs no oscillation charge even on a long interval.
example (a ν t d : ℝ) (ω : Noise) :
    oscillation a ν (fun _ ↦ capacity a ν) d t ω = 0 := by
  simp [oscillation]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
