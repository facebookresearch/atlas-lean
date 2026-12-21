/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Diagnostics.SerologicalIncidence

/-! Tests for the observation lag, forward substitution and positive-mass ties. -/

noncomputable section

open MeasureTheory Set Domains.Biology.Diagnostics.SerologicalIncidence

namespace DomainsTest.Biology.Diagnostics.SerologicalIncidence

-- Lag one is fully detectable and the lag-two response is half as large.
example : estimate (fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 1 / 2)
    (fun t ↦ if t = 1 then 1 / 2 else 1 / 8) 1 = -1 / 8 := by
  rw [estimate_step, Finset.sum_range_one, estimate_step]
  norm_num

example : frequency {true} (fun _ (i : Fin 2) (_ : Unit) ↦ decide (i.val = 0)) 3 () = 1 / 2 := by
  norm_num [frequency, Fin.sum_univ_two, Set.indicator]

-- One half of the population is infected on day zero. The two classes have identical
-- readings on that day and disjoint readings thereafter.
private def response (k : ℕ) (x : Bool) : ℝ := if x = decide (k ≠ 0) then 1 else 0

private lemma normalized (k : ℕ) : ∫ x, response k x ∂Measure.count = 1 := by
  rw [integral_count]
  cases k <;> simp [response]

private def half : Model (Measure.count : Measure Bool) where
  f t := if t = 0 then 1 / 2 else 0
  R := response
  P := response
  nonneg t := by split <;> norm_num
  bound T := by norm_num [prevalence]
  measurableR _ := measurable_of_finite _
  measurableP _ := measurable_of_finite _
  nonnegR k x := by unfold response; split <;> norm_num
  nonnegP k x := by unfold response; split <;> norm_num
  normalizedR := normalized
  normalizedP := normalized
  cohorts T x := by simp [prevalence, ite_mul]

example : loss half 0 ∅ univ = 1 / 2 ∧ loss half 0 univ ∅ = 1 / 2 := by
  simp only [loss, setIntegral_univ, half, normalized]
  norm_num [prevalence]

example : loss half 1 {true} {false} = 0 := by
  simp [loss, half, response]

example : ¬ Admissible half 0 ∅ ∅ := by
  simp [Admissible, classAE_iff, half, response]

example : (∫ x in {true}, half.R 1 x ∂Measure.count) ≠
    ∫ x in {true}, half.R 0 x ∂Measure.count := by
  simp [half, response]

end DomainsTest.Biology.Diagnostics.SerologicalIncidence
