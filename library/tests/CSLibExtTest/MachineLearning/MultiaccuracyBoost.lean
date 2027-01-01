/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MultiaccuracyBoost

/-! # Tests for `CSLibExt.MachineLearning.MultiaccuracyBoost` -/

namespace CSLibExtTest.MachineLearning.MultiaccuracyBoost

open MeasureTheory Cslib.MachineLearning.MultiaccuracyBoost

/-- A prediction of `3/4` rounds to `true`, and a prediction of `1/2` rounds to `false`. -/
example : roundPrediction (fun _ : Unit => (3 / 4 : ℝ)) () = true ∧
    roundPrediction (fun _ : Unit => (1 / 2 : ℝ)) () = false := by
  simp only [roundPrediction, decide_eq_true_eq, decide_eq_false_iff_not]
  norm_num

/-- A step of size `0` leaves the predictor unchanged. -/
example {X : Type*} (h : X → ℝ) (S : Set X) (p : X → ℝ) : logOddsUpdate 0 h S p = p := by
  funext x
  by_cases hx : x ∈ S <;> simp [logOddsUpdate, hx]

/-- Outside the updated set the predictor is unchanged. -/
example {X : Type*} (η : ℝ) (h : X → ℝ) (S : Set X) (p : X → ℝ) (x : X) (hx : x ∉ S) :
    logOddsUpdate η h S p x = p x := by
  simp [logOddsUpdate, hx]

/-- The three audited sets include the whole space. -/
example {X : Type*} (f₀ : X → ℝ) : (Set.univ : Set X) ∈ auditSets f₀ := Or.inl rfl

/-- A stopped run's output is one-sided multiaccurate, and auditing each test and its negation
gives main's two-sided multiaccuracy. -/
example {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {C : Set (X → ℝ)} {α : ℝ} {f₀ : X → ℝ} {T : ℕ}
    (R : BoostRun D (C ∪ (fun c => -c) '' C) α f₀ T) (hR : R.Stopped) :
    (Cslib.MachineLearning.multiaccuracyPredicate D).1 (R.f T) C α :=
  multiaccuracyPredicate_of_isOneSidedMultiaccurate D (R.isOneSidedMultiaccurate hR)

end CSLibExtTest.MachineLearning.MultiaccuracyBoost
