/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KStepRescueEstablishment

/-!
# Tests for the establishment and rescue of a doomed lineage

The hypotheses of `feller_establishment_and_rescue` (`IsFellerProcess` started at `1`, an
exponential variable independent of the path) describe the diffusion itself, whose construction is
out of scope here, so the tests use the theorem as a consumer would, for an abstract process
satisfying them:

* for `m ≤ 0` the lineage almost surely goes extinct, and for `m = 1/2` it establishes with the
  probability `1 - e^{-1}`;
* for `Λ = 0` no rescue genotype is produced, since the exponential variable is positive;
* the probability of rescue before extinction is at most the probability of extinction.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.KStepRescue
open WantedExt.Biology.PopulationGenetics.KStepRescueWanted

namespace DomainsTest.Biology.PopulationGenetics.KStepRescueEstablishment

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (m : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : IsFellerProcess m 1 P Z) (E : Ω → ℝ)
  (hE : P.map E = expMeasure 1) (hind : IndepFun E (fun w t => Z t w) P)

include hZ hE hind

/-- A lineage whose growth rate is not positive goes extinct almost surely. -/
example (hm : m ≤ 0) : P {w | ∀ t, 0 < Z t w} = 0 := by
  rw [(feller_establishment_and_rescue P m 0 le_rfl Z hZ E hE hind).1]
  simp [establishmentProb, not_lt.2 hm]

/-- A lineage of growth rate `1/2` establishes with the probability `1 - e^{-1}`. -/
example (hm : m = 1 / 2) :
    P {w | ∀ t, 0 < Z t w} = ENNReal.ofReal (1 - Real.exp (-1)) := by
  rw [(feller_establishment_and_rescue P m 0 le_rfl Z hZ E hE hind).1]
  subst hm
  norm_num [establishmentProb]

/-- Without mutation (`Λ = 0`), the probability of extinction with a rescue genotype is `0`. -/
example :
    P {w | (∃ t, Z t w = 0) ∧ E w ≤ 0 * ∫ t in Ioi (0 : ℝ), Z t.toNNReal w} = 0 := by
  rw [(feller_establishment_and_rescue P m 0 le_rfl Z hZ E hE hind).2.2, rescueProb_zero]
  simp

/-- The probability of extinction with a rescue genotype is at most the probability of
extinction. -/
example (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    P {w | (∃ t, Z t w = 0) ∧ E w ≤ Λ * ∫ t in Ioi (0 : ℝ), Z t.toNNReal w} ≤
      P {w | ∃ t, Z t w = 0} := by
  rw [(feller_establishment_and_rescue P m Λ hΛ Z hZ E hE hind).2.2]
  calc P {w | ∃ t, Z t w = 0} * ENNReal.ofReal (rescueProb m Λ)
      ≤ P {w | ∃ t, Z t w = 0} * 1 :=
        mul_le_mul_right (by simpa using rescueProb_le_one m Λ) _
    _ = P {w | ∃ t, Z t w = 0} := mul_one _

end DomainsTest.Biology.PopulationGenetics.KStepRescueEstablishment
