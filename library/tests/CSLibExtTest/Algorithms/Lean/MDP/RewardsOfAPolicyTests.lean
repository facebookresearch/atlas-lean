/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.RewardsOfAPolicy

/-!
# All the rewards that make a given policy optimal: tests

* Two states, the action `true` leading to the state `1` and `false` to the state `0`, the reward
  `1` for the action `true` and the discount `1/2`: the optimal value is `2` in both states and
  the action `false` loses `1`.
* The two worlds with the discount `1/2`: always playing the action `true` loses `2` from the state
  `0` in the second world for the first reward.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardsOfAPolicyTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RewardsOfAPolicy

-- The optimal value is `2` in both states, and the action `false` loses `1`.
example : optimalValue (withReward worldOne rewardTwo) (1 / 2) worldOne_stochastic (by norm_num)
      (by norm_num) = (fun _ ↦ 2) ∧
    ∀ s, optimalValue (withReward worldOne rewardTwo) (1 / 2) worldOne_stochastic (by norm_num)
      (by norm_num) s - qValue (withReward worldOne rewardTwo) (1 / 2)
        (optimalValue (withReward worldOne rewardTwo) (1 / 2) worldOne_stochastic (by norm_num)
          (by norm_num)) s false = 1 := by
  have h := (isOptimalFor_iff worldOne_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
    rewardTwo (fun _ ↦ true)).2 (fun _ ↦ 2) (fun _ x ↦ if x then 0 else 1)
    (fun _ x ↦ by cases x <;> norm_num) (fun _ ↦ rfl) (fun s x ↦ by
      cases x <;> simp [rewardTwo, worldOne] <;> norm_num)
  refine ⟨h.1.symm, fun s ↦ ?_⟩
  have := h.2 s false
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  exact this.symm

-- With the first reward and discount `1/2`, always playing `true` loses `2` from state `0` in the
-- second world.
example : optimalValue (withReward worldTwo (rewardOne (1 / 2))) (1 / 2) worldTwo_stochastic
      (by norm_num) (by norm_num) 0 -
    policyValue (withReward worldTwo (rewardOne (1 / 2))) (1 / 2) worldTwo_stochastic
      (by norm_num) (by norm_num) (fun _ ↦ true) 0 = 2 := by
  rw [(rewards_in_another_world (γ := 1 / 2) (by norm_num) (by norm_num)).2.2.2.1]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.RewardsOfAPolicyTests
