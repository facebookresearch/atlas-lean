/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Counts

/-!
# Checks for the two mutation counts
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

example {a ν : ℝ} {ω : Noise} (hw : Regular a ν ω) (hν : 0 < ν) (t : ℝ) (j : ℕ) :
    total a (markToll a ν (· = j)) t ω = sfs a ν ω t j :=
  total_markToll hw hν t (· = j)

example {a ν : ℝ} {ω : Noise} (hw : Regular a ν ω) (hν : 0 < ν) (t : ℝ) :
    total a (markToll a ν (0 < ·)) t ω = totalMutations a ν ω t :=
  total_markToll hw hν t (0 < ·)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
