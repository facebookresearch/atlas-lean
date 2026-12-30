/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.OrderOfProblems
import Mathlib.Tactic

/-!
# The order of problems: tests

* A problem of difficulty equal to the ability gives the gain `1/4`, so one step with this choice
  raises the ability by `η/4`.
* At the distance `s = log 2` the constant of the ladder is `2 + e^s + e^{-s} = 9/2`.
* With the hard problem at the initial ability (`d = θ₀`), the first bound of the last result reads
  `1 - e^{θ₀ - θ_T} ≤ T η`, with `θ_T` the ability after `T` steps.
* Training on problems one unit away from the ability for two steps of size `1` gives at least
  `2/(2 + e + e^{-1})`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.OrderOfProblemsTests

open Real Cslib.MachineLearning.VerifiableRewards.OrderOfProblems

example (θ : ℝ) : gain θ θ = 1 / 4 :=
  ((gain_le_quarter θ θ).2.2.2.1).2 rfl

example (η θ₀ : ℝ) : ability η (fun _ θ ↦ θ) θ₀ 1 = θ₀ + η / 4 := by
  change θ₀ + η * gain θ₀ θ₀ = θ₀ + η / 4
  rw [((gain_le_quarter θ₀ θ₀).2.2.2.1).2 rfl]
  ring

example : 2 + exp (log 2) + exp (-log 2) = 9 / 2 := by
  rw [exp_neg, exp_log (by norm_num)]
  norm_num

example (η θ₀ : ℝ) (hη : 0 ≤ η) (T : ℕ) :
    exp (θ₀ - θ₀) - exp (θ₀ - ability η (fun _ _ ↦ θ₀) θ₀ T) ≤ T * η :=
  (exp_le_of_constantDifficulty hη θ₀ θ₀ T).1

example (θ₀ : ℝ) : θ₀ + 2 * 1 / (2 + exp 1 + exp (-1)) ≤ ability 1 (fun _ θ ↦ θ + 1) θ₀ 2 := by
  have h := (le_ability_of_near (η := 1) zero_le_one (fun _ θ ↦ θ + 1) θ₀ 1).1 2
    (fun t _ ↦ by simp)
  simpa using h

end CSLibExtTest.MachineLearning.VerifiableRewards.OrderOfProblemsTests
