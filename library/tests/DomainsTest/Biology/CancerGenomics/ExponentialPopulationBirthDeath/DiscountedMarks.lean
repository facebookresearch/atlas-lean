/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.DiscountedMarks

/-!
# Discount at the first mark
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

example {a ν r : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hr : 0 < r) (H : ℕ → Prop) :
    (∫ t in Set.Ioi 0, exp (-(r * t)) * avg u (singleMark a ν H 0) t) =
      ν / (ν + (r + a)) * ∫ t in Set.Ioi 0, exp (-(r * t)) * testProb a u H t := by
  simpa using discount_singleMark ha hν hu hr H 0

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
