/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RewardWeightedRegression
import Mathlib.Tactic

/-!
# Reward-weighted regression: tests

* One state, two actions with rewards `1` and `2`, and `γ = 0`: the step sends the uniform policy
  to `(1/3, 2/3)`, and after `k` steps the ratio of the two probabilities is `(1/2)^k`, the ratio
  of the rewards raised to the power `k`.
* The same process with rewards `11` and `12`, that is with `10` added to the rewards: the step
  sends the uniform policy to `(11/23, 12/23)`, so the step is not invariant when a constant is
  added to the rewards.
* A deterministic policy is fixed by the step, so an action of probability `0` never comes back.
* Two states, `γ = 1/2`: both actions of the first state give `1` and lead to the second state,
  which stays there with rewards `1` and `2`. The step from the uniform policy raises the values
  from `(5/2, 3)` to `(31/12, 19/6)`, and the values of the iterates tend to `(3, 4)`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardWeightedRegressionTests

open Finset Convexity Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.RewardWeightedRegression

/-! ### One state and `γ = 0` -/

-- One state, two actions with rewards `r₀` and `r₁`.
private def oneState (r₀ r₁ : ℝ) : MDP Unit (Fin 2) ℝ where
  reward _ a := ![r₀, r₁] a
  prob _ _ _ := 1

private theorem oneState_stochastic (r₀ r₁ : ℝ) : (oneState r₀ r₁).Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

-- The uniform policy on the two actions.
private noncomputable def uniform : StochasticPolicy Unit (Fin 2) :=
  fun _ ↦ StdSimplex.ofWeights (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)

-- With `γ = 0` the action values are the rewards.
private theorem stochQValue_zero {r₀ r₁ : ℝ} (π : StochasticPolicy Unit (Fin 2)) (a : Fin 2) :
    stochQValue (oneState_stochastic r₀ r₁) le_rfl zero_lt_one π () a = ![r₀, r₁] a := by
  simp [stochQValue, qValue, oneState]

-- With `γ = 0` the value is the mean reward.
private theorem stochValue_zero {r₀ r₁ : ℝ} (π : StochasticPolicy Unit (Fin 2)) :
    stochValue (oneState r₀ r₁) 0 (oneState_stochastic r₀ r₁) le_rfl zero_lt_one π () =
      π.prob () 0 * r₀ + π.prob () 1 * r₁ := by
  rw [stochValue_eq (oneState_stochastic r₀ r₁) le_rfl zero_lt_one π (), Fin.sum_univ_two]
  simp [qValue, oneState]

private theorem uniform_prob (a : Fin 2) : uniform.prob () a = 1 / 2 := by
  simp [uniform, StochasticPolicy.prob]

example :
    (rwrStep (oneState_stochastic 1 2) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]) uniform).prob () 0 = 1 / 3 ∧
      (rwrStep (oneState_stochastic 1 2) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]) uniform).prob () 1 = 2 / 3 := by
  simp only [rwrStep_prob, stochQValue_zero, stochValue_zero, uniform_prob]
  norm_num

/-! ### Adding a constant to the rewards changes the step -/

example :
    (rwrStep (oneState_stochastic 11 12) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]) uniform).prob () 0 = 11 / 23 := by
  simp only [rwrStep_prob, stochQValue_zero, stochValue_zero, uniform_prob]
  norm_num

/-! ### After `k` steps the probabilities are proportional to `π₀(a) r(a)^k` -/

example (k : ℕ) :
    ((rwrStep (oneState_stochastic 1 2) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]))^[k] uniform).prob () 0 /
      ((rwrStep (oneState_stochastic 1 2) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]))^[k] uniform).prob () 1 =
        (1 / 2) ^ k := by
  induction k with
  | zero => simp [uniform_prob]
  | succ k ih =>
    rw [Function.iterate_succ_apply', rwrStep_prob, rwrStep_prob, stochQValue_zero,
      stochQValue_zero, pow_succ, ← ih]
    have hV := stochValue_pos (oneState_stochastic 1 2) le_rfl zero_lt_one
      (fun _ a ↦ by fin_cases a <;> norm_num [oneState])
      ((rwrStep (oneState_stochastic 1 2) le_rfl zero_lt_one
        (fun _ a ↦ by fin_cases a <;> norm_num [oneState]))^[k] uniform) ()
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp

/-! ### A deterministic policy is fixed -/

example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ s a, 0 < M.reward s a)
    (σ : S → A) (s : S) (a : A) :
    (rwrStep hM hγ0 hγ1 hr (StochasticPolicy.ofDet σ)).prob s a =
      (StochasticPolicy.ofDet σ).prob s a := by
  have hV : stochValue M γ hM hγ0 hγ1 (StochasticPolicy.ofDet σ) s =
      stochQValue hM hγ0 hγ1 (StochasticPolicy.ofDet σ) s (σ s) := by
    rw [stochValue_eq hM hγ0 hγ1 _ s]
    simp [StochasticPolicy.ofDet_prob, stochQValue]
  rw [rwrStep_prob, StochasticPolicy.ofDet_prob, hV]
  split_ifs with h
  · rw [h, one_mul, div_self (stochQValue_pos hM hγ0 hγ1 hr _ s (σ s)).ne']
  · rw [zero_mul, zero_div]

/-! ### Two states and `γ = 1/2` -/

-- Both states lead to state `1`; the reward is `1` in state `0` and `1` or `2` in state `1`.
private def twoStates : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 then 1 else ![1, 2] a
  prob _ _ s' := if s' = 1 then 1 else 0

private theorem twoStates_stochastic : twoStates.Stochastic :=
  ⟨fun _ _ s' ↦ by simp only [twoStates]; split_ifs <;> norm_num, fun _ _ ↦ by simp [twoStates]⟩

private theorem twoStates_reward_pos (s a : Fin 2) : 0 < twoStates.reward s a := by
  fin_cases s <;> fin_cases a <;> norm_num [twoStates]

private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

-- The value and the step of this process with `γ = 1/2`.
private noncomputable abbrev val (π : StochasticPolicy (Fin 2) (Fin 2)) : Fin 2 → ℝ :=
  stochValue twoStates (1 / 2) twoStates_stochastic half_nonneg half_lt_one π

private noncomputable abbrev step :
    StochasticPolicy (Fin 2) (Fin 2) → StochasticPolicy (Fin 2) (Fin 2) :=
  rwrStep twoStates_stochastic half_nonneg half_lt_one twoStates_reward_pos

private theorem stochQValue_twoStates (π : StochasticPolicy (Fin 2) (Fin 2)) (s a : Fin 2) :
    stochQValue twoStates_stochastic half_nonneg half_lt_one π s a =
      twoStates.reward s a + 1 / 2 * val π 1 := by
  unfold stochQValue qValue
  rw [Fin.sum_univ_two]
  change twoStates.reward s a + 1 / 2 * ((if (0 : Fin 2) = 1 then (1 : ℝ) else 0) * val π 0 +
    (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) * val π 1) = _
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add]

private theorem val_zero (π : StochasticPolicy (Fin 2) (Fin 2)) :
    val π 0 = 1 + 1 / 2 * val π 1 := by
  have h := stochValue_eq twoStates_stochastic half_nonneg half_lt_one π 0
  have hs := π.sum_prob 0
  rw [Fin.sum_univ_two] at h hs
  change val π 0 = π.prob 0 0 * stochQValue twoStates_stochastic half_nonneg half_lt_one π 0 0 +
    π.prob 0 1 * stochQValue twoStates_stochastic half_nonneg half_lt_one π 0 1 at h
  rw [h, stochQValue_twoStates, stochQValue_twoStates]
  simp only [twoStates, ↓reduceIte]
  linear_combination (1 + 1 / 2 * val π 1) * hs

private theorem val_one (π : StochasticPolicy (Fin 2) (Fin 2)) :
    val π 1 = 2 * (π.prob 1 0 + 2 * π.prob 1 1) := by
  have h := stochValue_eq twoStates_stochastic half_nonneg half_lt_one π 1
  have hs := π.sum_prob 1
  rw [Fin.sum_univ_two] at h hs
  change val π 1 = π.prob 1 0 * stochQValue twoStates_stochastic half_nonneg half_lt_one π 1 0 +
    π.prob 1 1 * stochQValue twoStates_stochastic half_nonneg half_lt_one π 1 1 at h
  rw [stochQValue_twoStates, stochQValue_twoStates] at h
  simp only [twoStates, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  linear_combination 2 * h + val π 1 * hs

-- The uniform policy.
private noncomputable def uniform₂ : StochasticPolicy (Fin 2) (Fin 2) :=
  fun _ ↦ StdSimplex.ofWeights (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)

private theorem uniform₂_prob (s a : Fin 2) : uniform₂.prob s a = 1 / 2 := by
  simp [uniform₂, StochasticPolicy.prob]

private theorem val_uniform₂ : val uniform₂ 0 = 5 / 2 ∧ val uniform₂ 1 = 3 := by
  rw [val_zero, val_one, uniform₂_prob, uniform₂_prob]
  norm_num

-- The values after one step.
example : val (step uniform₂) 0 = 31 / 12 ∧ val (step uniform₂) 1 = 19 / 6 := by
  have h : ∀ a, (step uniform₂).prob 1 a = 1 / 2 * (twoStates.reward 1 a + 3 / 2) / 3 := fun a ↦ by
    rw [rwrStep_prob, stochQValue_twoStates, uniform₂_prob]
    change 1 / 2 * (twoStates.reward 1 a + 1 / 2 * val uniform₂ 1) / val uniform₂ 1 = _
    rw [val_uniform₂.2]
    norm_num
  rw [val_zero, val_one, h, h]
  norm_num [twoStates]

-- The first theorem in state `1`: the gain is at least the variance `1/4` divided by the value `3`.
example : 1 / 12 ≤ val (step uniform₂) 1 - val uniform₂ 1 := by
  have h := le_stochValue_rwrStep_sub twoStates_stochastic half_nonneg half_lt_one
    twoStates_reward_pos uniform₂ 1
  rw [Fin.sum_univ_two, stochQValue_twoStates, stochQValue_twoStates, uniform₂_prob,
    uniform₂_prob] at h
  change (1 / 2 * (twoStates.reward 1 0 + 1 / 2 * val uniform₂ 1 - val uniform₂ 1) ^ 2 +
    1 / 2 * (twoStates.reward 1 1 + 1 / 2 * val uniform₂ 1 - val uniform₂ 1) ^ 2) /
      val uniform₂ 1 ≤ val (step uniform₂) 1 - val uniform₂ 1 at h
  refine le_trans (le_of_eq ?_) h
  rw [val_uniform₂.2]
  norm_num [twoStates]

-- The second theorem: the values of the iterates tend to the optimal values `3` and `4`.
example : Filter.Tendsto (fun k ↦ val (step^[k] uniform₂) 0) Filter.atTop (nhds 3) ∧
    Filter.Tendsto (fun k ↦ val (step^[k] uniform₂) 1) Filter.atTop (nhds 4) := by
  have hopt := DiscountedLP.isLeast_primalFeasible twoStates_stochastic half_nonneg half_lt_one
  set W := optimalValue twoStates (1 / 2) twoStates_stochastic half_nonneg half_lt_one
  have hq : ∀ (U : Fin 2 → ℝ) s a, qValue twoStates (1 / 2) U s a =
      twoStates.reward s a + 1 / 2 * U 1 := fun U s a ↦ by simp [qValue, twoStates]
  have hfeas : ∀ s a, qValue twoStates (1 / 2) W s a ≤ W s := hopt.1
  have hle : W ≤ ![3, 4] := hopt.2 fun s a ↦ by
    rw [hq]
    fin_cases s <;> fin_cases a <;> norm_num [twoStates]
  have h1 : W 1 = 4 := by
    have a1 := hfeas 1 1
    have a2 := hle 1
    rw [hq] at a1
    norm_num [twoStates] at a1 a2
    linarith
  have h0 : W 0 = 3 := by
    have a1 := hfeas 0 1
    have a2 := hle 0
    rw [hq, h1] at a1
    norm_num [twoStates] at a1 a2
    linarith
  have hpos : ∀ s a, 0 < uniform₂.prob s a := fun s a ↦ by
    rw [uniform₂_prob]
    norm_num
  rw [← h0, ← h1]
  exact ⟨(tendsto_stochValue_rwrStep_iterate twoStates_stochastic half_nonneg half_lt_one
      twoStates_reward_pos hpos 0).2,
    (tendsto_stochValue_rwrStep_iterate twoStates_stochastic half_nonneg half_lt_one
      twoStates_reward_pos hpos 1).2⟩

end CSLibExtTest.Algorithms.Lean.MDP.RewardWeightedRegressionTests
