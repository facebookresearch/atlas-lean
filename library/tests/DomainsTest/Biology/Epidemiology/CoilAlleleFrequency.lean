/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoilAlleleFrequency

/-! # Tests for `Domains.Biology.Epidemiology.CoilAlleleFrequency` -/

namespace DomainsTest.Biology.Epidemiology.CoilAlleleFrequency

open Cslib.MachineLearning.Bayesian Domains.Biology.Epidemiology.CoilAlleleFrequency
open MeasureTheory ProbabilityTheory

/-- Five samples at two assays. The last sample has a polymorphic call at the second assay, so its
alternate call at the first assay does not count; the fourth sample has no call at the first. -/
private def calls : Fin 5 → Fin 2 → Option (Fin 3) :=
  ![![some 1, some 0], ![some 1, none], ![some 0, some 1], ![none, some 0], ![some 1, some 2]]

-- At the first assay there are three calls from presumed single infections, two of them alternate.
example :
    haveI := isProbabilityMeasureBeta one_pos one_pos
    ∫ p, p ∂((binomialKernel 3)†(betaMeasure 1 1)) 2 = 3 / 5 := by
  have h := posteriorMean_alleleFrequency_of_presumedSingle calls 0
  have hn : Finset.card {s ∈ {s | ∀ j, calls s j ≠ some 2} | calls s 0 ≠ none} = 3 := by decide
  have hk : Finset.card {s ∈ {s | ∀ j, calls s j ≠ some 2} | calls s 0 = some 1} = 2 := by decide
  simp only [hn, hk] at h
  rw [h]
  norm_num

-- When every sample has a polymorphic call, the estimate is the prior mean `1 / 2`.
example :
    haveI := isProbabilityMeasureBeta one_pos one_pos
    ∫ p, p ∂((binomialKernel 0)†(betaMeasure 1 1)) 0 = 1 / 2 := by
  have h := posteriorMean_alleleFrequency_of_presumedSingle
    (fun _ _ => some 2 : Fin 4 → Fin 1 → Option (Fin 3)) 0
  simpa using h

end DomainsTest.Biology.Epidemiology.CoilAlleleFrequency
