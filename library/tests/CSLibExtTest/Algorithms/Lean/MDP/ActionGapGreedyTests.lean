/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ActionGapGreedy

/-!
# Tests for the exact optimality of greedy policies within half the action gap

One state with a self-loop and two actions, reward `1` for `true` and `0` for `false`, discount
`1/2`. The optimal value is `2`, the action values of `V*` are `2` and `1`, so the action gap is
`1`.

* The value `3/2` is within `1/2` of `V*`, and `2 · (1/2) · (1/2) < 1`: its greedy policy is
  optimal.
* Value iteration from `0` (at distance `2`): its greedy policy is optimal after `k = 2`
  iterations, since `2 · (1/2)^3 · 2 < 1`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ActionGapGreedy

open Cslib.Algorithms.Lean.MarkovDecision

/-- One state, two actions: reward `1` for `true` and `0` for `false`, and a self-loop. -/
def twoAction : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem twoAction_stochastic : twoAction.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoAction]⟩

theorem qValue_twoAction (V : Unit → ℝ) (s : Unit) (a : Bool) :
    qValue twoAction (1 / 2) V s a = (if a then 1 else 0) + 1 / 2 * V () := by
  simp [qValue, twoAction]

theorem optimalValue_twoAction :
    optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num) =
      fun _ => 2 := by
  refine (eq_optimalValue_of_bellman_eq twoAction_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [qValue_twoAction]
    cases a <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    rw [qValue_twoAction]
    norm_num

-- The action gap is `1`.
theorem gap_twoAction (s : Unit) (a : Bool) :
    qValue twoAction (1 / 2)
        (optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num)) s a =
        optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num) s ∨
      qValue twoAction (1 / 2)
          (optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num)) s a ≤
        optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num) s - 1 := by
  rw [optimalValue_twoAction, qValue_twoAction]
  cases a
  · right; norm_num
  · left; norm_num

theorem dist_le (c d r : ℝ) (h : |c - d| ≤ r) (hr : 0 ≤ r) :
    dist (fun _ : Unit => c) (fun _ : Unit => d) ≤ r :=
  (dist_pi_le_iff hr).2 fun _ => by rwa [Real.dist_eq]

-- The greedy policy of `3/2` is optimal.
example : policyValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num)
      (greedy twoAction (1 / 2) fun _ => 3 / 2) =
    optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num) := by
  refine (policyValue_eq_optimalValue_of_actionGap twoAction_stochastic (by norm_num)
    (by norm_num) gap_twoAction).1 _ _ ?_ (policyBellman_greedy _)
  rw [optimalValue_twoAction]
  have h := dist_le (3 / 2) 2 (1 / 2) (by norm_num [abs_of_neg]) (by norm_num)
  linarith

-- The greedy policy of value iteration from `0` is optimal after two iterations.
example : policyValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num)
      (greedy twoAction (1 / 2) (valueIteration twoAction (1 / 2) 2 fun _ => 0)) =
    optimalValue twoAction (1 / 2) twoAction_stochastic (by norm_num) (by norm_num) := by
  refine (policyValue_eq_optimalValue_of_actionGap twoAction_stochastic (by norm_num)
    (by norm_num) gap_twoAction).2 _ 2 ?_
  rw [optimalValue_twoAction]
  have h := dist_le 0 2 2 (by norm_num) (by norm_num)
  nlinarith

end CSLibExtTest.Algorithms.Lean.MDP.ActionGapGreedy
