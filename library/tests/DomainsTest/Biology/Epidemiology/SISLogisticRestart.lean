/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SISLogisticRestart
import Mathlib.Tactic.NormNum

/-! # Tests for the stationary mass of the logistic SIS chain with restart -/

open Filter Topology ProbabilityTheory
open WantedExt.Biology.Epidemiology.SISLogisticRestart

/-- An empty population cannot restart. -/
example (α β ε : ℝ) : stationaryMass α β ε 0 0 = 1 := by
  simp [stationaryMass, finiteBirthDeathWeight]

/-- With population two and rates `(1, 2, 3)`, the weights are `1, 3, 3/2`. -/
example : stationaryMass 1 2 3 2 2 = 3 / 11 := by
  norm_num [stationaryMass, finiteBirthDeathWeight, Finset.prod_filter,
    Fin.prod_univ_two, WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted.sisRateMatrix]
  rw [Fin.sum_univ_three]
  norm_num

/-- For reproduction ratio two, the limiting conditional mean is two. -/
example : Tendsto (fun M : ℕ =>
    let p := fun x : ℕ => (poissonMeasure (Real.toNNReal (M / 2))).real {x}
    (∑ x ∈ Finset.range M, (M : ℝ) / ((M : ℝ) - x) * p x) / ∑ x ∈ Finset.range M, p x)
    atTop (𝓝 2) := by
  convert (stationaryMass_poisson_and_normal_limit 1 2 3 (by norm_num) (by norm_num)
    (by norm_num)).2.1 using 1 <;> norm_num
