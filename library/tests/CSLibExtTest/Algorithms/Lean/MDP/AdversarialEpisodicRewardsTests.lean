/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AdversarialEpisodicRewards
import Mathlib.Tactic

/-!
# Exponential weights in episodic decision processes with adversarial rewards: tests

* One step: the learner is exponential weights on the rewards, and the theorem gives Hedge's
  bound `log |A| / η + η K / 8`.
* Two states, two actions and two steps, in which the action chooses the next state, with rate
  `log 2` and two episodes: in the first the reward `1` is at the state `true` at the second step,
  in the second at the state `false`. From the state `false` the learner gets `1/2` and then `1/3`,
  the policy that always goes to `true` gets `1` and then `0`, and the regret against it is `1/6`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.AdversarialEpisodicTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.AdversarialEpisodic

/-! ### One step -/

-- With one step the cumulative action values are the cumulative rewards.
private theorem cumQ_one {S A : Type*} [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ)
    (r : ℕ → ℕ → S → A → ℝ) (η : ℕ → ℝ) (x : S) (a : A) :
    ∀ k, cumQ P r η 1 k 0 x a = ∑ j ∈ range k, r j 0 x a
  | 0 => rfl
  | k + 1 => by
    rw [sum_range_succ, ← cumQ_one P r η x a k]
    simp [cumQ, stageQ, stageValue]

/-- With one step, the theorem is the bound `log |A| / η + η K / 8` of exponential weights on the
rewards of the episodes. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : ℕ → S → A → S → ℝ)
    (hP0 : ∀ h x a y, 0 ≤ P h x a y) (hP1 : ∀ h x a, ∑ y, P h x a y = 1)
    (r : ℕ → ℕ → S → A → ℝ) (hr : ∀ k h x a, 0 ≤ r k h x a ∧ r k h x a ≤ 1) (K : ℕ)
    (p : S → A → ℝ) (hp0 : ∀ x a, 0 ≤ p x a) (hp1 : ∀ x, ∑ a, p x a = 1) (s : S) {η : ℝ}
    (hη : 0 < η) :
    ∑ k ∈ range K, (∑ a, p s a * r k 0 s a - ∑ a, Real.exp (η * ∑ j ∈ range k, r j 0 s a) /
        (∑ b, Real.exp (η * ∑ j ∈ range k, r j 0 s b)) * r k 0 s a) ≤
      Real.log (Fintype.card A) / η + η * K / 8 := by
  have h := (regret_learner_le hP0 hP1 r hr 1 K (fun _ => p) (fun _ => hp0) (fun _ => hp1) s).1
    (fun _ => η) (fun _ _ => hη)
  simp only [stageValue, learner, expWeights, cumQ_one, mul_zero, sum_const_zero, add_zero,
    sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero, one_pow, mul_one] at h
  simpa only [sub_mul, sum_sub_distrib] using h

/-! ### Two states and two steps -/

-- The action chooses the next state.
private def moveTo : ℕ → Bool → Bool → Bool → ℝ := fun _ _ a y => if y = a then 1 else 0

-- In the first episode the reward is at the state `true` at the second step, afterwards at the
-- state `false`.
private def reward : ℕ → ℕ → Bool → Bool → ℝ :=
  fun k h x _ => if h = 1 ∧ x = decide (k = 0) then 1 else 0

-- The rate `log 2`.
private noncomputable def rate : ℕ → ℝ := fun _ => Real.log 2

-- The policy that always goes to `true`.
private def goTrue : ℕ → Bool → Bool → ℝ := fun _ _ a => if a = true then 1 else 0

private theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

/-- In the first episode the learner plays uniformly and gets `1/2` from the state `false`. -/
theorem value_first :
    stageValue moveTo (reward 0) (learner moveTo reward rate 2 0) 0 2 false = 1 / 2 := by
  simp [stageValue, learner, expWeights, cumQ, moveTo, reward]

/-- In the second episode the learner goes to `true` with probability `2/3` at the first step. -/
theorem learner_second (x : Bool) :
    learner moveTo reward rate 2 1 0 x true = 2 / 3 ∧
      learner moveTo reward rate 2 1 0 x false = 1 / 3 := by
  simp [learner, expWeights, cumQ, stageQ, stageValue, moveTo, reward, rate,
    exp_log_two]
  norm_num

/-- In the second episode the learner gets `1/3` from the state `false`. -/
theorem value_second :
    stageValue moveTo (reward 1) (learner moveTo reward rate 2 1) 0 2 false = 1 / 3 := by
  simp [stageValue, learner, expWeights, cumQ, stageQ, moveTo, reward, rate,
    exp_log_two]
  norm_num

/-- The policy that always goes to `true` gets `1` and then `0`, so the regret of the learner
against it over the two episodes is `1/6`, within the bound `2 + 5 log 2 / 4` of the theorem. -/
example : ∑ k ∈ range 2, (stageValue moveTo (reward k) goTrue 0 2 false -
      stageValue moveTo (reward k) (learner moveTo reward rate 2 k) 0 2 false) = 1 / 6 ∧
    (1 / 6 : ℝ) ≤ ∑ h ∈ range 2,
      (Real.log (Fintype.card Bool) / rate h + rate h * (2 : ℕ) * ((2 : ℝ) - h) ^ 2 / 8) := by
  have hg0 : stageValue moveTo (reward 0) goTrue 0 2 false = 1 := by
    simp [stageValue, goTrue, moveTo, reward]
  have hg1 : stageValue moveTo (reward 1) goTrue 0 2 false = 0 := by
    simp [stageValue, goTrue, moveTo, reward]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [sum_range_succ, sum_range_zero, zero_add, hg0, hg1, value_first, value_second]
    norm_num
  · have h1 : Real.log 2 / Real.log 2 = 1 := div_self hl.ne'
    simp only [sum_range_succ, sum_range_zero, zero_add, rate, Fintype.card_bool]
    norm_num [h1]
    nlinarith

end Cslib.Algorithms.Lean.MarkovDecision.AdversarialEpisodicTests
