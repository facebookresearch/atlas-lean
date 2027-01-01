/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.GeneratingFunction

/-!
# Time translation at the root
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Delaying both the observation and death leaves both child ages unchanged.
example (a t l v : ℝ) (k : ℕ) (w : Noise × Noise) :
    rootSize a (t + v) (l + v) k w = rootSize a t l k w := by
  simp [rootSize]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
