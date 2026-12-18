/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DiscreteTimeSIRChangePoints
import Mathlib.Tactic.NormNum

/-!
# Tests for the discrete-time SIR model with change points

* On the input of the transient dip (population `1`, initial counts `(9/10, 1/10, 0)`, rate `1`
  on day `0`, recovery rate `1/10`), the first Euler step gives the counts
  `(81/100, 9/50, 1/100)`, which still add up to the population.
* With the same counts and recovery rate, reports with a reporting delay of `0` agree with the
  new incidence of day `1` at time `1`, the weekly multiplier being `1` for the weekly amplitude
  `1`.
-/

open WantedExt.Biology.DiscreteTimeSIRChangePointsWanted

/-- The first Euler step of the transient-dip input. -/
example : discreteTimeSIRModel.susceptible dipInput 1 = 81 / 100 ∧
    discreteTimeSIRModel.infected dipInput 1 = 9 / 50 ∧
    discreteTimeSIRModel.recovered dipInput 1 = 1 / 100 := by
  have hr : transmission dipInput.changes dipInput.params ((0 : ℕ) : ℝ) = 1 := by
    simp [transmission, dipInput, dipParams, ramp, max_def, min_def]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [discreteTimeSIRModel, eulerCounts, hr] <;>
    simp [dipInput, dipParams] <;>
    norm_num

/-- The counts of an input add up to its population on every day. -/
example (a : Input) (k : ℕ) : discreteTimeSIRModel.susceptible a k +
    discreteTimeSIRModel.infected a k + discreteTimeSIRModel.recovered a k = a.population :=
  discreteTimeSIRModel.closed a k

/-- With the weekly amplitude `1` the weekly multiplier is `1`, so with delay `0` the report at
time `1` is the new incidence of day `1`. -/
example : discreteTimeSIRModel.reports dipInput 1 = discreteTimeSIRModel.incidence dipInput 0 := by
  rw [discreteTimeSIRModel.reports_eq, discreteTimeSIRModel.unmodulated_eq]
  simp [weekly, dailyAt, dipInput, dipParams]
