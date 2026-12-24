/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ViralLoadDoseResponse

/-!
# Tests for the viral-load dose–response model of the individual reproduction number

Witnesses for the declarations of `Domains.Biology.Epidemiology.ViralLoadDoseResponse`:

* the Hill function is `0` at viral load `0` for a nonzero Hill coefficient, `1/2` at `V = λ`, and
  lies in `[0, 1]` (`λ = 2`, `α = 3`, `V = 5`);
* the exposure-contact law with `θ = 4`, `ρ = 2` has mean `4` and variance `8`;
* the law of the secondary infections of a step is `δ₀` for `P = 0` and the exposure-contact law
  for `P = 1`;
* the law of the individual reproduction number of a constant viral load `5` is a probability
  measure.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.ViralLoadDoseResponse

namespace DomainsTest.Biology.Epidemiology.ViralLoadDoseResponse

example {lam alpha : ℝ} (ha : alpha ≠ 0) : doseResponse lam alpha 0 = 0 := by
  simp [doseResponse, Real.zero_rpow ha]

example : doseResponse 2 3 2 = 1 / 2 := doseResponse_self (by norm_num)

example : 0 ≤ doseResponse 2 3 5 ∧ doseResponse 2 3 5 ≤ 1 :=
  ⟨doseResponse_nonneg (by norm_num) (by norm_num),
    doseResponse_le_one (by norm_num) (by norm_num)⟩

example : ∫ x, x ∂exposureContactLaw 4 2 = 4 :=
  integral_exposureContactLaw (by norm_num) (by norm_num)

example : variance id (exposureContactLaw 4 2) = 8 := by
  rw [variance_exposureContactLaw (by norm_num) (by norm_num)]
  norm_num

example (η : Measure ℝ) : stepTransmissionLaw 0 η = Measure.dirac 0 := by
  simp [stepTransmissionLaw]

example (η : Measure ℝ) : stepTransmissionLaw 1 η = η := by
  simp [stepTransmissionLaw]

example : IsProbabilityMeasure (individualReproductionLaw 2 3 4 2 fun _ => 5) :=
  isProbabilityMeasure_individualReproductionLaw (by norm_num) (by norm_num) (by norm_num)
    fun _ => by norm_num

end DomainsTest.Biology.Epidemiology.ViralLoadDoseResponse
