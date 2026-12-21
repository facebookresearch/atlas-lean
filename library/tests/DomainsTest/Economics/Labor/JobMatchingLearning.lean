/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.JobMatchingLearning
import Mathlib.Tactic.NormNum

/-!
# Tests for job matching with learning

Check the posterior coefficients, the value equations at certainty, and the two competing
causes of separation. The example uses the low endpoint for unemployment income and unequal
bargaining weights.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Economics.Labor.JobMatchingLearning

private noncomputable def params : Parameters where
  r := 1
  δ := 1
  μL := 0
  μH := 9
  σ := 3
  p₀ := 1 / 3
  b := 0
  κ := 3
  η := 1 / 3
  β := 1 / 4
  r_pos := by norm_num
  δ_pos := by norm_num
  quality_lt := by norm_num
  σ_pos := by norm_num
  prior_mem := by norm_num [mem_Ioo]
  income_mem := by norm_num [mem_Icc]
  κ_pos := by norm_num
  elasticity_mem := by norm_num [mem_Ioo]
  weight_mem := by norm_num [mem_Ioo]

example : params.expectedOutput params.p₀ = 3 ∧ params.halfVariance params.p₀ = 2 / 9 := by
  norm_num [params, Parameters.expectedOutput, Parameters.halfVariance, Parameters.volatility,
    Parameters.signalToNoise]

example (e : Parameters) : e.halfVariance 0 = 0 ∧ e.halfVariance 1 = 0 := by
  simp [Parameters.halfVariance, Parameters.volatility]

-- At tightness one, a worker finds a job at rate one. In the high state the two match
-- values are 2 and 3, of which the worker's surplus over unemployment is 1.
example : ValueEquations params (params.jobFindingRate 1) 1 (fun _ ↦ 2) (fun _ ↦ 3)
    (fun _ ↦ 3) {1} ∧ NashSharing params 1 (fun _ ↦ 2) (fun _ ↦ 3) 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    norm_num [NashSharing, params, Parameters.jobFindingRate, Parameters.expectedOutput,
      Parameters.halfVariance, Parameters.volatility]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Parameters}

example (L : Learning e P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[L.p t | L.F s] =ᵐ[P] L.p s :=
  L.martingale.condExp_ae_eq hst

example (E : Economy e P) : 0 < e.jobFindingRate (E.v / E.a) :=
  Real.rpow_pos_of_pos (div_pos E.vacancies E.searchers.1) _

example (E : Economy e P) (ω : Ω) (t : ℝ≥0) (h : E.p t ω = E.cutoff) : E.duration ω ≤ t :=
  min_le_of_left_le (hittingAfter_le_of_mem zero_le (show E.p t ω ∈ Iic E.cutoff from h.le))

example (E : Economy e P) (ω : Ω) (t : ℝ≥0) (h : 0 < E.N t ω) : E.duration ω ≤ t :=
  min_le_of_right_le (hittingAfter_le_of_mem zero_le h)

end Domains.Economics.Labor.JobMatchingLearning
