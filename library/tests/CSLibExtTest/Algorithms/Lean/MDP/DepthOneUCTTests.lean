/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DepthOneUCT
import Mathlib.Tactic.NormNum

/-!
# Tests for UCT at one decision node

* Two actions whose rewards are $1$ for the first and $0$ for the second, and $C_p = 1/\sqrt 2$: UCT
  plays the first action, then the second, and then the first again.
* The same two actions given by a simulator with sure rewards: for every table that UCT of horizon
  $1$ reaches after two episodes, the third episode selects the first action.

The second example assumes that the table is reached after two episodes; every other hypothesis
is proved.
-/

open scoped NNReal
open Cslib.Algorithms.Lean.MarkovDecision.UCT Cslib.MachineLearning.UCB1

-- The exploration constant one over the square root of two.
private noncomputable def halfRootTwo : ℝ≥0 := ⟨√2 / 2, by positivity⟩

private lemma two_mul_halfRootTwo : 2 * (halfRootTwo : ℝ) = √2 := by
  change 2 * (√2 / 2) = √2
  ring

-- Rewards `1` for the first action and `0` for the second.
private def payoffs : Fin 2 → ℕ → ℝ := fun a _ => if a = 0 then 1 else 0

private lemma ucb1Arm_lt {x : Fin 2 → ℕ → ℝ} {t : ℕ} (ht : t < 2) : ucb1Arm x t = ⟨t, ht⟩ := by
  rw [ucb1Arm.eq_1, dite_eq_left ht]

private lemma plays_payoffs :
    depthOneArm halfRootTwo payoffs 0 = 0 ∧ depthOneArm halfRootTwo payoffs 1 = 1 ∧
      depthOneArm halfRootTwo payoffs 2 = 0 := by
  rw [depthOneArm_eq_ucb1Arm two_mul_halfRootTwo]
  refine ⟨ucb1Arm_lt (by norm_num), ucb1Arm_lt (by norm_num), ?_⟩
  -- after one play of each action, the first has the larger index
  have hcount : ∀ k : Fin 2, Nat.count (ucb1Arm payoffs · = k) 2 = 1 := by
    intro k
    simp only [Nat.count_succ, Nat.count_zero, ucb1Arm_lt (show 0 < 2 by norm_num),
      ucb1Arm_lt (show 1 < 2 by norm_num)]
    fin_cases k <;> simp
  have h := (isUCB1Run_ucb1Arm payoffs).2 2 le_rfl 0
  by_contra hne
  have h1 : ucb1Arm payoffs 2 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨_, rfl⟩ with h | h
    · exact absurd h hne
    · exact h
  rw [h1] at h
  simp only [ucb1Index, hcount, Finset.range_one, Finset.sum_singleton, payoffs] at h
  norm_num at h

example :
    depthOneArm halfRootTwo payoffs 0 = 0 ∧ depthOneArm halfRootTwo payoffs 1 = 1 ∧
      depthOneArm halfRootTwo payoffs 2 = 0 :=
  plays_payoffs

-- The simulator of the two actions with sure rewards.
private noncomputable def sureSim : Simulator Unit (Fin 2) :=
  ⟨⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty⟩, fun _ a => PMF.pure ((), payoffs a 0)⟩

example (γ : ℝ) {T : Table Unit (Fin 2)}
    (hT : T ∈ (episodes sureSim halfRootTwo γ 1 () 2).support) :
    select sureSim.toMenu halfRootTwo T 0 () = 0 := by
  obtain ⟨x, hx, -, hsel, -⟩ :=
    exists_stacks_of_mem_support_episodes sureSim (fun _ => rfl) halfRootTwo γ hT
  have hxp : x = payoffs := by
    funext a m
    obtain ⟨s, hs⟩ := hx a m
    simp only [sureSim, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs
    rw [hs.2]
    rfl
  rw [hsel, hxp]
  exact plays_payoffs.2.2
