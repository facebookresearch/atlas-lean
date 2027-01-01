/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ModifiedPolicyIteration

/-!
# Tests for modified policy iteration

* A one-state, one-action MDP with reward `1` and discount `1/2`, whose optimal value is `2`:
  from `V 0 = 0`, one step of modified policy iteration with `m = 2` evaluation steps gives
  `3/2`, above the value-iteration iterate `1`, and the rate bound `2 - 3/2 ≤ (1/2) * 2` holds.
* With one evaluation step, modified policy iteration is value iteration, and the sandwich of the
  main theorem is tight at the bottom.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ModifiedPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision

/-- One state, one action, reward `1` and a self-loop. -/
def oneState : MDP Unit Unit ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

theorem bellman_oneState (V : Unit → ℝ) (s : Unit) :
    bellman oneState (1 / 2) V s = 1 + 1 / 2 * V () := by
  simp [bellman, qValue, oneState]

theorem policyBellman_oneState (π : Unit → Unit) (V : Unit → ℝ) (s : Unit) :
    policyBellman oneState (1 / 2) π V s = 1 + 1 / 2 * V () := by
  simp [policyBellman, qValue, oneState]

theorem optimalValue_oneState :
    optimalValue oneState (1 / 2) oneState_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  refine (eq_optimalValue_of_bellman_eq oneState_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  rw [bellman_oneState]
  norm_num

-- One step with two evaluation steps from `0` gives `3/2`.
example : modifiedPolicyIteration oneState (1 / 2) 2 1 (fun _ => 0) () = 3 / 2 := by
  rw [modifiedPolicyIteration_succ, Function.iterate_succ_apply', policyBellman_oneState,
    Function.iterate_one, policyBellman_oneState]
  simp [modifiedPolicyIteration]
  norm_num

-- The value-iteration iterate is `1`, below `3/2`.
example : valueIteration oneState (1 / 2) 1 (fun _ => 0) () = 1 := by
  rw [valueIteration, Function.iterate_one, bellman_oneState]
  norm_num

-- The hypothesis `V 0 ≤ T (V 0)` holds for `V 0 = 0`, and the theorem gives the rate bound.
example : (2 : ℝ) - modifiedPolicyIteration oneState (1 / 2) 2 1 (fun _ => 0) () ≤
    (1 / 2) ^ 1 * dist (fun _ : Unit => (2 : ℝ)) (fun _ => 0) := by
  have h₀ : (fun _ : Unit => (0 : ℝ)) ≤ bellman oneState (1 / 2) (fun _ => 0) := fun s => by
    rw [bellman_oneState]
    norm_num
  have h := ((modifiedPolicyIteration_spec oneState_stochastic (by norm_num) (by norm_num)
    (m := 2) (by norm_num) h₀ 1).2.2 ()).2
  rwa [optimalValue_oneState] at h

-- With one evaluation step: value iteration, and the lower bound of the sandwich is an equality.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (k : ℕ)
    (V : S → ℝ) : valueIteration M γ k V = modifiedPolicyIteration M γ 1 k V :=
  (modifiedPolicyIteration_one k V).symm

end CSLibExtTest.Algorithms.Lean.MDP.ModifiedPolicyIteration
