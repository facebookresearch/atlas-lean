/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BellmanResidualMinimisation
import CSLibExt.Algorithms.Lean.MDP.TransitionConcentration

/-!
# Tests for Bellman residual minimisation in weighted norms

* The sup-norm form `2 γ d / (1 - γ)`, and the weaker constant `2 / (1 - γ)`.
* After `n` steps of value iteration from `V`, the greedy policy loses at most
  `2 γ ^ (n + 1) ‖V - T V‖ / (1 - γ)`, which implies
  `optimalValue_sub_policyValue_greedy_valueIteration_le`.
* The case `p = 1` of the weighted bound.
* A transition concentration coefficient `C(μ) ≤ C` gives the hypothesis `P(s, a, y) ≤ C μ(y)`.
* The constant is attained: from state `0`, action `true` leads to the absorbing state `1` with
  reward `2` and action `false` to the absorbing state `2` with reward `0`; with `γ = 1/2` and
  `W = (1, 2, 2)` the residual is `(0, 1, -1)`, both actions tie in state `0`, and the policy
  taking `false` loses exactly `2 = γ (1 - (-1)) / (1 - γ)` in state `0`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BellmanResidualMinimisation

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex Convexity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- The sup-norm form, and the weaker constant `2 / (1 - γ)`. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    {π : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W) {d : ℝ}
    (hd : ∀ s, |bellman M γ W s - W s| ≤ d) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * γ * d / (1 - γ) ∧
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * d / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have h := ((optimalValue_sub_policyValue_le_bellmanResidual hM hγ0 hγ1 hgreedy).1 (-d) d
    (fun s => abs_le.1 (hd s)) s).2
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd s)
  have e : γ * (d - -d) / (1 - γ) = 2 * γ * d / (1 - γ) := by ring
  rw [e] at h
  refine ⟨h, h.trans ?_⟩
  rw [div_le_div_iff_of_pos_right h1γ]
  nlinarith

/-- The greedy policy after `n` steps of value iteration from `V`: the bound of the first item for
`T^n V`, whose residual is at most `γ ^ n ‖V - T V‖`, and the weaker bound of
`optimalValue_sub_policyValue_greedy_valueIteration_le`. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (V : S → ℝ)
    (n : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (greedy M γ (valueIteration M γ n V)) s ≤
      2 * γ * (dist V (bellman M γ V) * γ ^ n) / (1 - γ) ∧
    2 * γ * (dist V (bellman M γ V) * γ ^ n) / (1 - γ) ≤
      2 * γ * (dist V (bellman M γ V) * γ ^ n / (1 - γ)) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hd : ∀ k s, |bellman M γ (valueIteration M γ k V) s - valueIteration M γ k V s| ≤
      dist V (bellman M γ V) * γ ^ k := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [pow_zero, mul_one, ← Real.dist_eq, dist_comm]
      exact dist_le_pi_dist V (bellman M γ V) s
    | succ k ih =>
      intro s
      have hs : valueIteration M γ (k + 1) V = bellman M γ (valueIteration M γ k V) :=
        Function.iterate_succ_apply' _ _ _
      rw [hs, pow_succ', mul_left_comm]
      exact abs_bellman_sub_le hM hγ0 ih s
  set d := dist V (bellman M γ V) * γ ^ n
  have hd0 : 0 ≤ d := mul_nonneg dist_nonneg (pow_nonneg hγ0 n)
  refine ⟨?_, ?_⟩
  · have h := ((optimalValue_sub_policyValue_le_bellmanResidual hM hγ0 hγ1
      (policyBellman_greedy (M := M) (γ := γ) (valueIteration M γ n V))).1 (-d) d
      (fun s => abs_le.1 (hd n s)) s).2
    exact h.trans (le_of_eq (by ring))
  · have : d ≤ d / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      nlinarith
    gcongr

/-- The case `p = 1` of the weighted bound. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    {π πstar : S → A} (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) {ν μ : S → ℝ}
    {C : ℝ} (hν : ∀ s, 0 ≤ ν s) (hμ : ∀ s, 0 ≤ μ s)
    (hD : ∀ y, ∑ s, ν s * ((∑ x, visitation (transitionMatrix_mem_rowStochastic hM πstar) hγ0 hγ1
      s x * M.prob x (πstar x) y + ∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0
      hγ1 s x * M.prob x (π x) y) / 2) ≤ C * μ y) :
    ∑ s, ν s * |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ≤
      2 * γ / (1 - γ) * C * ∑ s, μ s * |bellman M γ W s - W s| := by
  have h := (optimalValue_sub_policyValue_le_bellmanResidual hM hγ0 hγ1 hgreedy).2.1 1 le_rfl
    πstar hstar ν μ C 0 hν hμ hD
  simpa only [Real.rpow_one, div_one, sub_zero] using h

/-- A transition concentration coefficient at most `C` gives `P(s, a, y) ≤ C μ(y)`, the
hypothesis of the third item of the first theorem. -/
example [Nonempty S] (M : MDP S A ℝ) (hM : M.Stochastic) (μ : StdSimplex ℝ S) {C : ℝ}
    (hC0 : 0 ≤ C) (h : transitionConcentrationCoefficient M hM μ ≤ ENNReal.ofReal C)
    (s : S) (a : A) (y : S) : M.prob s a y ≤ C * μ.weights y := by
  have hy := (transitionConcentrationCoefficient_le_iff M hM μ _).1 h s a y
  rcases (μ.weights_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    by_contra hlt
    rw [not_le] at hlt
    rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.2 hlt)] at hy
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hy)
  · rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.2 hpos) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hpos.le)] at hy
    exact hy

/-- The process of the attained example. -/
noncomputable def ex : MDP (Fin 3) Bool ℝ where
  reward s _ := if s = 1 then 2 else 0
  prob s a s' := if s' = (if s = 0 then (if a then 1 else 2) else s) then 1 else 0

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun _ _ _ => by simp only [ex]; split_ifs <;> norm_num, fun s a => by simp [ex]⟩

/-- The function `W = (1, 2, 2)`. -/
noncomputable def exW : Fin 3 → ℝ := ![1, 2, 2]

theorem qValue_ex (V : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    qValue ex (1 / 2) V s a = (if s = 1 then 2 else 0) +
      1 / 2 * V (if s = 0 then (if a then 1 else 2) else s) := by
  simp [qValue, ex]

/-- The two actions tie at `W` in every state. -/
theorem qValue_ex_W (s : Fin 3) (a : Bool) :
    qValue ex (1 / 2) exW s a = qValue ex (1 / 2) exW s false := by
  rw [qValue_ex, qValue_ex]
  fin_cases s <;> cases a <;> simp [exW]

theorem bellman_ex_W (s : Fin 3) : bellman ex (1 / 2) exW s = qValue ex (1 / 2) exW s false :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => (qValue_ex_W s a).le)
    (Finset.le_sup' (qValue ex (1 / 2) exW s) (Finset.mem_univ false))

theorem policyValue_ex_false :
    policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) (fun _ => false) =
      ![0, 4, 0] := by
  refine (eq_policyValue_of_policyBellman_eq ex_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  change qValue ex (1 / 2) ![0, 4, 0] s false = ![0, 4, 0] s
  rw [qValue_ex]
  fin_cases s <;> norm_num

theorem optimalValue_ex :
    optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) = ![2, 4, 0] := by
  refine (eq_optimalValue_of_bellman_eq ex_stochastic (by norm_num) (by norm_num)
    (funext fun s => le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_)).symm
  · rw [qValue_ex]
    fin_cases s <;> cases a <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    rw [qValue_ex]
    fin_cases s <;> norm_num

/-- The residual of `W` lies in `[-1, 1]`, and the policy taking `false`, greedy for `W`, loses
exactly the bound `γ (1 - (-1)) / (1 - γ) = 2` in state `0`. -/
example : (∀ s, -1 ≤ bellman ex (1 / 2) exW s - exW s ∧ bellman ex (1 / 2) exW s - exW s ≤ 1) ∧
    policyBellman ex (1 / 2) (fun _ => false) exW = bellman ex (1 / 2) exW ∧
    optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) 0 -
        policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) (fun _ => false) 0 =
      1 / 2 * (1 - -1) / (1 - 1 / 2) := by
  refine ⟨fun s => ?_, funext fun s => (bellman_ex_W s).symm, ?_⟩
  · rw [bellman_ex_W, qValue_ex]
    fin_cases s <;> norm_num [exW]
  · rw [optimalValue_ex, policyValue_ex_false]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.BellmanResidualMinimisation
