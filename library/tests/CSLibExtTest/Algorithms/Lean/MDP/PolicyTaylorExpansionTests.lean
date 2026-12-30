/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LocalSurrogate
import CSLibExt.Algorithms.Lean.MDP.PolicyTaylorExpansion

/-!
**Tests of the Taylor expansion of the value of a policy.** The expansion of a policy around
itself has only zero terms. With the first term, the expansion averaged over initial weights is
the local surrogate of trust-region methods. On a process with two states and the actions *stay*
and *move*, expanding the policy that moves with probability $t$ around the policy that stays, each
term is $-2 t \gamma / (1 - \gamma)$ times the previous one, so the ratio $\gamma \varepsilon /
(1 - \gamma)$ of the bound on the remainder, with $\varepsilon = 2 t$, is exact, and the terms do
not tend to $0$ when $\gamma \varepsilon \ge 1 - \gamma$.

Source: derived here.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PolicyTaylorExpansion

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open Finset Filter Topology

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### A policy around itself -/

-- All the terms of the expansion of a policy around itself vanish.
theorem taylorTerm_self (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : StochasticPolicy S A) (k : ℕ) : taylorTerm hM hγ0 hγ1 μ μ k = 0 := by
  cases k with
  | zero =>
    simp only [taylorTerm, sub_self, zero_mul, sum_const_zero]
    rw [mrpValue_const, zero_div]
    rfl
  | succ k =>
    simp only [taylorTerm, sub_self, zero_mul, sum_const_zero]
    rw [mrpValue_const, zero_div]
    rfl

/-! ### The first term and the local surrogate -/

-- With the first term, the expansion averaged over initial weights `w` is the local surrogate.
theorem localSurrogate_eq_taylor (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : S → ℝ)
    (π μ : StochasticPolicy S A) :
    localSurrogate hM hγ0 hγ1 w μ π =
      ∑ x₀, w x₀ * (stochValue M γ hM hγ0 hγ1 μ x₀ + taylorTerm hM hγ0 hγ1 π μ 0 x₀) := by
  have h1 := (value_taylor_expansion hM hγ0 hγ1 π μ).2.1
  have hγ : (1 - γ) ≠ 0 := by linarith
  rw [localSurrogate, policyObjective, sum_visitationFrequency_mul]
  simp only [mul_add, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x₀ _ => ?_
  rw [h1 x₀]
  unfold occupancy
  rw [sum_visitation_mul]
  field_simp


/-! ### Two states, stay or move -/

-- The action `false` stays and the action `true` moves to the other state; moving from `false`
-- earns `1`, moving from `true` earns `-1`, and staying earns `0`.
private def twoStates : MDP Bool Bool ℝ where
  reward x a := if a then (if x then -1 else 1) else 0
  prob x a y := if a then (if y = x then 0 else 1) else (if y = x then 1 else 0)

private theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩ <;> cases x <;> cases a <;> try cases y
  all_goals simp [twoStates]

-- The policy that stays.
private noncomputable def stay : StochasticPolicy Bool Bool := ofDet fun _ => false

-- The policy that moves with probability `t`.
private noncomputable def moveWith (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    StochasticPolicy Bool Bool :=
  mix t h0 h1 stay (ofDet fun _ => true)

private theorem stay_prob (x a : Bool) : stay.prob x a = if a then 0 else 1 := by
  cases a <;> simp [stay, ofDet_prob]

private theorem moveWith_prob {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x a : Bool) :
    (moveWith t h0 h1).prob x a = if a then t else 1 - t := by
  cases a <;> simp [moveWith, mix_prob, stay, ofDet_prob]

-- The two policies differ by `ε = 2 t` in every state.
theorem sum_abs_moveWith_sub_stay {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : Bool) :
    ∑ a, |(moveWith t h0 h1).prob x a - stay.prob x a| = 2 * t := by
  simp only [Fintype.sum_bool, moveWith_prob, stay_prob, ↓reduceIte, Bool.false_eq_true]
  rw [show 1 - t - 1 = -t by ring, abs_neg, abs_of_nonneg h0, sub_zero, abs_of_nonneg h0]
  ring

-- The policy that stays has value `0` and action values equal to the rewards.
private theorem stay_value (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    stochValue twoStates γ twoStates_stochastic hγ0 hγ1 stay = 0 := by
  symm
  refine eq_stochValue twoStates_stochastic hγ0 hγ1 stay fun x => ?_
  cases x <;> simp [stay_prob, qValue, twoStates]

private theorem stay_qValue (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x a : Bool) :
    stochQValue twoStates_stochastic hγ0 hγ1 stay x a = twoStates.reward x a := by
  simp [stochQValue, qValue, stay_value]

-- In the chain of `stay`, every state is absorbing.
private theorem stay_kernel (x y : Bool) :
    policyKernel twoStates stay x y = if y = x then 1 else 0 := by
  cases x <;> cases y <;> simp [policyKernel, stay_prob, twoStates]

-- The value of a reward in the chain of `stay` is the reward divided by `1 - γ`.
private theorem stay_mrpValue (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : Bool → ℝ) :
    mrpValue (policyKernel twoStates stay) (policyKernel_mem twoStates_stochastic stay) hγ0 hγ1 c =
      fun x => c x / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  symm
  refine eq_mrpValue _ hγ0 hγ1 fun x => ?_
  cases x <;> simp [stay_kernel] <;> field_simp <;> ring

-- One step of the recursion of the terms.
private theorem taylorTerm_moveWith_succ (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (k : ℕ) (P : ℝ)
    (h : ∀ x, taylorTerm twoStates_stochastic hγ0 hγ1 (moveWith t h0 h1) stay k x =
      P * (if x then -1 else 1)) (x : Bool) :
    taylorTerm twoStates_stochastic hγ0 hγ1 (moveWith t h0 h1) stay (k + 1) x =
      -(γ * (2 * t) / (1 - γ)) * P * (if x then -1 else 1) := by
  have hγ : (1 - γ) ≠ 0 := by linarith
  simp only [taylorTerm, stay_mrpValue, h]
  cases x <;> simp [moveWith_prob, stay_prob, twoStates] <;> field_simp <;> ring

-- Each term is `-2 t γ / (1 - γ)` times the previous one.
theorem taylorTerm_moveWith (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (k : ℕ) (x : Bool) :
    taylorTerm twoStates_stochastic hγ0 hγ1 (moveWith t h0 h1) stay k x =
      (-(γ * (2 * t) / (1 - γ))) ^ k * (t / (1 - γ)) * (if x then -1 else 1) := by
  have hγ : (1 - γ) ≠ 0 := by linarith
  induction k generalizing x with
  | zero =>
    simp only [taylorTerm, stay_mrpValue, stay_qValue]
    cases x <;> simp [moveWith_prob, stay_prob, twoStates]
    ring
  | succ k ih =>
    rw [taylorTerm_moveWith_succ hγ0 hγ1 h0 h1 k _ ih x]
    ring

-- When `γ ε ≥ 1 - γ`, with `ε = 2 t` and `t > 0`, the terms do not tend to `0`.
theorem not_tendsto_taylorTerm_moveWith (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (hge : 1 - γ ≤ γ * (2 * t)) :
    ¬ Tendsto (fun k => taylorTerm twoStates_stochastic hγ0 hγ1 (moveWith t h0.le h1) stay k false)
      atTop (𝓝 0) := by
  have hγ : 0 < 1 - γ := by linarith
  intro h
  have hpos : 0 < t / (1 - γ) := div_pos h0 hγ
  have hge' : ∀ k, t / (1 - γ) ≤
      |taylorTerm twoStates_stochastic hγ0 hγ1 (moveWith t h0.le h1) stay k false| := by
    intro k
    rw [taylorTerm_moveWith]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hpos]
    have hρ : 1 ≤ |γ * (2 * t) / (1 - γ)| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hγ]
      linarith
    nlinarith [one_le_pow₀ (n := k) hρ]
  have h2 := (h.abs).eventually (gt_mem_nhds (by simpa using hpos))
  obtain ⟨k, hk⟩ := h2.exists
  have := hge' k
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.PolicyTaylorExpansion
