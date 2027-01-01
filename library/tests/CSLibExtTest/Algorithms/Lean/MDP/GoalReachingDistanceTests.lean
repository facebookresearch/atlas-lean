/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GoalReachingDistance
import Mathlib.Tactic

/-!
# Tests for the discounted value of reaching a goal

All the tests use the discount `1 / 2` and processes with a single action.

* `slip` is a chain on three states: from `0` it moves to `1` or stays, from `1` it moves to `2` or
  slips back to `0`, each with probability `1 / 2`, and `2` stays. The values of the goal `2` are
  `(1/11, 3/11, 1)` (`goalValue_slip_two`), those of the goal `1` are `(1/3, 1, 0)`
  (`goalValue_slip_one`) and those of the goal `0` are `(1, 1/4, 0)` (`goalValue_slip_zero`). The
  subgoal `1` is on the way from `0` to `2`, with equality (`subgoal_on_the_way`); the subgoal `0`
  is off the way from `1` to `2`, with strict inequality (`subgoal_off_the_way`).
* `oneWay` is a process on two states: from `0` it moves to `1`, and from `1` it moves to `0` or
  stays, each with probability `1 / 2`. The distance from `0` to `1` is `1`, and the distance from
  `1` to `0` is larger (`not_symmetric`).
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.GoalReachingDistance

namespace CSLibExtTest.Algorithms.Lean.MDP.GoalReachingDistance

/-! ### A chain with slips -/

-- The chain with slips on three states.
noncomputable def slip : MDP (Fin 3) Unit ℝ where
  reward _ _ := 0
  prob s _ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 0, 1]] s

theorem slip_stochastic : slip.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases s' <;> norm_num [slip]
  · fin_cases s <;> norm_num [slip, Fin.sum_univ_three]

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

-- A function with the value `1` at the goal and the equations elsewhere is the value.
theorem eq_goalValue_slip (g : Fin 3) (W : Fin 3 → ℝ) (hg : W g = 1)
    (hW : ∀ s, s ≠ g → W s = 1 / 2 * ∑ s', slip.prob s () s' * W s') :
    W = goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one g := by
  refine ((goal_reaching_value slip_stochastic half_nonneg half_lt_one g).1).2.2 W hg
    fun s h => ?_
  rw [hW s h]
  simp

theorem goalValue_slip_two :
    goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 2 = ![1 / 11, 3 / 11, 1] := by
  refine (eq_goalValue_slip 2 _ (by simp) fun s h => ?_).symm
  fin_cases s <;> first | exact absurd rfl h | norm_num [slip, Fin.sum_univ_three]

theorem goalValue_slip_one :
    goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 1 = ![1 / 3, 1, 0] := by
  refine (eq_goalValue_slip 1 _ (by simp) fun s h => ?_).symm
  fin_cases s <;> first | exact absurd rfl h | norm_num [slip, Fin.sum_univ_three]

theorem goalValue_slip_zero :
    goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 0 = ![1, 1 / 4, 0] := by
  refine (eq_goalValue_slip 0 _ (by simp) fun s h => ?_).symm
  fin_cases s <;> first | exact absurd rfl h | norm_num [slip, Fin.sum_univ_three]

-- Every path from `0` to `2` goes through `1`: the subgoal `1` costs nothing.
theorem subgoal_on_the_way :
    goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 1 0 *
        goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 2 1 =
      goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 2 0 := by
  rw [goalValue_slip_one, goalValue_slip_two]
  norm_num

-- Going back to `0` on the way from `1` to `2` costs a factor.
theorem subgoal_off_the_way :
    goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 0 1 *
        goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 2 0 <
      goalValue slip (1 / 2) slip_stochastic half_nonneg half_lt_one 2 1 := by
  rw [goalValue_slip_zero, goalValue_slip_two]
  norm_num

/-! ### A distance that is not symmetric -/

-- From `0` the process moves to `1`; from `1` it moves to `0` or stays.
noncomputable def oneWay : MDP (Fin 2) Unit ℝ where
  reward _ _ := 0
  prob s _ := ![![0, 1], ![1 / 2, 1 / 2]] s

theorem oneWay_stochastic : oneWay.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases s' <;> norm_num [oneWay]
  · fin_cases s <;> norm_num [oneWay, Fin.sum_univ_two]

theorem goalValue_oneWay_one :
    goalValue oneWay (1 / 2) oneWay_stochastic half_nonneg half_lt_one 1 = ![1 / 2, 1] := by
  refine (((goal_reaching_value oneWay_stochastic half_nonneg half_lt_one 1).1).2.2 _
    (by simp) fun s h => ?_).symm
  fin_cases s <;> first | exact absurd rfl h | norm_num [oneWay, Fin.sum_univ_two]

theorem goalValue_oneWay_zero :
    goalValue oneWay (1 / 2) oneWay_stochastic half_nonneg half_lt_one 0 = ![1, 1 / 3] := by
  refine (((goal_reaching_value oneWay_stochastic half_nonneg half_lt_one 0).1).2.2 _
    (by simp) fun s h => ?_).symm
  fin_cases s <;> first | exact absurd rfl h | norm_num [oneWay, Fin.sum_univ_two]

theorem not_symmetric :
    goalDistance oneWay (1 / 2) oneWay_stochastic half_nonneg half_lt_one 0 1 = 1 ∧
      1 < goalDistance oneWay (1 / 2) oneWay_stochastic half_nonneg half_lt_one 1 0 := by
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [goalDistance, goalValue_oneWay_one]
    simp only [Matrix.cons_val_zero]
    exact div_self hlog.ne
  · rw [goalDistance, goalValue_oneWay_zero, lt_div_iff_of_neg hlog, one_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end CSLibExtTest.Algorithms.Lean.MDP.GoalReachingDistance
