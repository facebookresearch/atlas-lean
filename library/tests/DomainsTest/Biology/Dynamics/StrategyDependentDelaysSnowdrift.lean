/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StrategyDependentDelaysSnowdrift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tests for Snowdrift-type games with strategy-dependent time delays: for the payoffs
`a, b, c, d = 1, 3, 2, 1/2` (so `d < a < b`) and the delays `τ_C, τ_D = 2, 1`, the
stationary-state function is strictly decreasing on `[0, 1]`, positive at `0` and negative at `1`,
so there is exactly one interior stationary frequency; and with the delays exchanged, a frequency
with a positive growth rate lies above the undelayed mixed equilibrium `5/7`. -/

open Set

namespace DomainsTest.Biology.Dynamics.StrategyDependentDelaysSnowdrift

open Domains.Biology.Dynamics.StrategyDependentDelays

-- The test game has `d < a < b`.
theorem order_test : ((1 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2) ∨ ((1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 3) ∨
    (1 : ℝ) = 3 ∨ (2 : ℝ) = 1 / 2 :=
  Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)

-- With `τ_C > τ_D`, the stationary-state function decreases strictly on `[0, 1]`.
theorem strictAntiOn_test : StrictAntiOn (stationaryFunction 1 3 2 (1 / 2) 2 1) (Icc 0 1) :=
  ((snowdrift_stationaryFrequency (a := 1) (b := 3) (c := 2) (d := 1 / 2) (τC := 2) (τD := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2 order_test).1 (by norm_num)

-- With `a = 1 ≥ 1` and `τ_C > τ_D`, `F(1) < 0`.
theorem stationaryFunction_one_test : stationaryFunction 1 3 2 (1 / 2) 2 1 1 < 0 :=
  ((snowdrift_stationaryFrequency (a := 1) (b := 3) (c := 2) (d := 1 / 2) (τC := 2) (τD := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num)).2.2 le_rfl

-- `F(0) = log 6 + 1 - 1/12 > 0`.
theorem stationaryFunction_zero_test : 0 < stationaryFunction 1 3 2 (1 / 2) 2 1 0 := by
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  unfold stationaryFunction payoff
  norm_num
  linarith

-- So the test game has exactly one interior stationary frequency.
theorem existsUnique_stationaryFrequency_test :
    ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ IsStationaryFrequency 1 3 2 (1 / 2) 2 1 x :=
  ((snowdrift_stationaryFrequency (a := 1) (b := 3) (c := 2) (d := 1 / 2) (τC := 2) (τD := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2 order_test).2.2.2
    (mul_neg_of_pos_of_neg stationaryFunction_zero_test stationaryFunction_one_test)

-- With the delays exchanged, a frequency with a positive growth rate lies above `x* = 5/7`.
theorem lt_of_growthRate_pos_test {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hgr : 0 < growthRate 1 3 2 (1 / 2) 1 2 x) : 5 / 7 < x := by
  have h := ((snowdrift_stationaryFrequency (a := 1) (b := 3) (c := 2) (d := 1 / 2) (τC := 1)
    (τD := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 x hx hgr).2 (by norm_num)
  norm_num at h
  exact h

end DomainsTest.Biology.Dynamics.StrategyDependentDelaysSnowdrift
