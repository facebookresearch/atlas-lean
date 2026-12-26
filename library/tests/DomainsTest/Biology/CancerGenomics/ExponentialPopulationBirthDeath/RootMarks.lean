/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.RootMarks

/-!
# Observation and death cutoffs
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- At a mark age the mark counts, provided it precedes death.
example {a ν : ℝ} {ω : Noise} {n : ℕ} (h : mutationAge ν ω [] n < lifetime a ω [])
    (H : ℕ → Prop) : singleMark a ν H n (mutationAge ν ω [] n) ω =
      test H (popSize a ω (mutationAge ν ω [] n)) := by
  simp [singleMark, h]

-- A mark coinciding with death never contributes.
example {a ν : ℝ} {ω : Noise} {n : ℕ} (h : mutationAge ν ω [] n = lifetime a ω [])
    (H : ℕ → Prop) (t : ℝ) : singleMark a ν H n t ω = 0 := by
  simp [singleMark, h]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
