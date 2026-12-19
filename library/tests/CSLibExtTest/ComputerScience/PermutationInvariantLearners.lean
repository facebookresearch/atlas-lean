/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PermutationInvariantLearners
import CSLibExt.MachineLearning.PACLearning.RiskBridge

/-!
# Permutation-invariant learners tests

The expected leave-one-out error of majority vote on three boolean observations is its expected
risk on two, for every law on the observations; the same expectation read through CSLib's error.
-/

namespace CSLibExtTest.ComputerScience.PermutationInvariantLearners

open MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut (IsPermutationInvariant
  leaveOneOutError integral_leaveOneOutError_eq_integral_risk)
open CSLibExt.MachineLearning.GeneralizationBounds (risk)
open Cslib.MachineLearning.PACLearning (zeroOneLoss error risk_zeroOneLoss_eq_toReal_error)

/-- Count the `true` labels in a sample. -/
private def countTrue {m : ℕ} (S : Fin m → Bool × Bool) : ℕ :=
  ∑ i, if (S i).2 then 1 else 0

/-- Majority vote over the sample labels, ignoring the query point. -/
private def majorityLearner : ∀ m : ℕ, (Fin m → Bool × Bool) → Bool → Bool :=
  fun m S _ => decide (m / 2 < countTrue S)

/-- The label count is unchanged by permuting the sample. -/
private theorem countTrue_comp_perm {m : ℕ} (S : Fin m → Bool × Bool)
    (π : Equiv.Perm (Fin m)) : countTrue (S ∘ π) = countTrue S := by
  simp only [countTrue, Function.comp_apply]
  exact Equiv.sum_comp π (fun j => if (S j).2 then (1 : ℕ) else 0)

/-- Majority vote is permutation invariant. -/
private theorem majorityLearner_perm : IsPermutationInvariant majorityLearner := by
  intro m S π
  unfold majorityLearner
  rw [countTrue_comp_perm]

/-- The fitted zero-one loss of majority vote on two observations is measurable. -/
private theorem majorityLearner_meas : Measurable
    fun p : (Fin 2 → Bool × Bool) × (Bool × Bool) =>
      zeroOneLoss (majorityLearner 2 p.1) p.2 :=
  measurable_of_countable _

-- Expected leave-one-out error of majority vote on three points is its expected risk on two.
example (D : Measure (Bool × Bool)) [IsProbabilityMeasure D] :
    (∫ S, leaveOneOutError (majorityLearner 2) S
      ∂(Measure.pi fun _ : Fin (2 + 1) => D))
      = ∫ T, risk zeroOneLoss D (majorityLearner 2 T)
        ∂(Measure.pi fun _ : Fin 2 => D) :=
  integral_leaveOneOutError_eq_integral_risk 2 majorityLearner majorityLearner_perm D
    majorityLearner_meas

-- The same expectation read through CSLib's error.
example (D : Measure (Bool × Bool)) [IsProbabilityMeasure D] :
    (∫ S, leaveOneOutError (majorityLearner 2) S
      ∂(Measure.pi fun _ : Fin (2 + 1) => D))
      = ∫ T, (error D (majorityLearner 2 T)).toReal
        ∂(Measure.pi fun _ : Fin 2 => D) := by
  have hbridge : ∀ h : Bool → Bool, risk zeroOneLoss D h = (error D h).toReal :=
    fun h => risk_zeroOneLoss_eq_toReal_error D h MeasurableSet.of_discrete
  rw [integral_leaveOneOutError_eq_integral_risk 2 majorityLearner majorityLearner_perm D
    majorityLearner_meas]
  simp only [hbridge]

end CSLibExtTest.ComputerScience.PermutationInvariantLearners
