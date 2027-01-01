/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ClassificationPolicyIteration
import CSLibExt.Algorithms.Lean.MDP.MarkovPolicy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for classification-based policy iteration

* A one-state bandit with two actions, rewards `1` and `0`, `γ = 1/2`: for the policy `π` that
  always takes the bad action, `V^π = 0`, the greedy gaps are `0` and `1`, `V* = 2`, and the
  first theorem gives `V* - V^π ≤ γ · 2 + 2 L(π) = 3` for the actual loss `2`.
* If the class contains a policy greedy for `V^π`, the chosen policy has loss at most `2 ε + 2 b` on
  the event of the second theorem.
* Truncated rollouts: the action value of the `N`-stage value of `π`, which stands for the expected
  return of a rollout over `N + 1` steps, is within `γ^(N+1) ‖V^π‖` of `Q^π`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ClassificationPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- One state, two actions; reward `1` for `true` and `0` for `false`. -/
noncomputable def bandit : MDP (Fin 1) Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem bandit_stochastic : bandit.Stochastic :=
  ⟨fun _ _ _ => by norm_num [bandit], fun _ _ => by simp [bandit]⟩

theorem qValue_bandit (γ : ℝ) (V : Fin 1 → ℝ) (s : Fin 1) (a : Bool) :
    qValue bandit γ V s a = (if a then 1 else 0) + γ * V 0 := by
  simp [qValue, bandit, Subsingleton.elim _ (0 : Fin 1)]

theorem policyValue_bandit_false :
    policyValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num) (fun _ => false) =
      fun _ => 0 := by
  refine (eq_policyValue_of_policyBellman_eq bandit_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  simp [policyBellman, qValue, bandit]

theorem optimalValue_bandit :
    optimalValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  refine (eq_optimalValue_of_bellman_eq bandit_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> norm_num [qValue_bandit]) ?_
  exact le_trans (by norm_num [qValue_bandit]) (Finset.le_sup' _ (Finset.mem_univ true))

/-- The greedy gap of the always-bad policy is `1`, that of the good policy `0`. -/
theorem greedyGap_bandit (a : Bool) :
    bellman bandit (1 / 2) (fun _ => 0) 0 - qValue bandit (1 / 2) (fun _ => 0) 0 a =
      if a then 0 else 1 := by
  have hb : bellman bandit (1 / 2) (fun _ => 0) 0 = 1 := by
    simp only [bellman]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> norm_num [qValue_bandit]) ?_
    exact le_trans (by norm_num [qValue_bandit]) (Finset.le_sup' _ (Finset.mem_univ true))
  rw [hb]
  cases a <;> norm_num [qValue_bandit]

/-- The first theorem for the always-bad policy, with `ν = ρ = 1`, `C = 1` and `m = 2`: the loss
`V* - V^π = 2` is at most `γ m + C L / (1 - γ) = 1 + 2 = 3`. -/
example : optimalValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num) 0 -
    policyValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num) (fun _ => false) 0 =
      2 ∧
    ∑ s, (1 : ℝ) * (optimalValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num) s -
      policyValue bandit (1 / 2) bandit_stochastic (by norm_num) (by norm_num)
        (fun _ => false) s) ≤ 3 := by
  have hvis : ∀ s x : Fin 1, visitation (transitionMatrix_mem_rowStochastic bandit_stochastic
      (fun _ => false)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s x = 1 := by
    intro s x
    have h := sum_visitation (transitionMatrix_mem_rowStochastic bandit_stochastic
      (fun _ => false)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s
    rwa [Fin.sum_univ_one, Subsingleton.elim 0 x] at h
  have h := (optimalValue_sub_policyValue_le_greedyGap bandit_stochastic
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => false) (fun _ => false)).2
    (fun _ => 1) (fun _ => 1) 1 2 (fun _ => zero_le_one)
    (fun s => by rw [optimalValue_bandit, policyValue_bandit_false]; norm_num)
    (fun x => by simp only [Fin.sum_univ_one, one_mul]; exact (hvis 0 x).le)
  rw [policyValue_bandit_false] at h
  simp only [greedyGap_bandit, Fin.sum_univ_one] at h
  refine ⟨by rw [optimalValue_bandit, policyValue_bandit_false]; norm_num, ?_⟩
  rw [policyValue_bandit_false]
  norm_num at h ⊢
  linarith

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Truncated rollouts.** `qValue` of the `N`-stage value of `π` stands for the expected return of
a rollout over `N + 1` steps from `(s, a)` that then follows `π`; this action value is within
`γ^(N+1) ‖V^π‖` of the action value, so `b = γ^(N+1) ‖V^π‖` bounds the bias. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (N : ℕ) (s : S) (a : A) :
    |qValue M γ (nStageValue M γ (fun _ => π) N 0) s a -
        qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a| ≤
      γ ^ (N + 1) * ‖policyValue M γ hM hγ0 hγ1 π‖ := by
  set V := policyValue M γ hM hγ0 hγ1 π
  have hfix : nStageValue M γ (fun _ => π) N V = V := by
    rw [nStageValue_const, Function.iterate_fixed (policyBellman_policyValue hM hγ0 hγ1 π)]
  have hd := dist_nStageValue_le hM hγ0 hγ1 (fun _ => π) N 0 V
  rw [hfix, dist_zero_left] at hd
  have hpt : ∀ y, |nStageValue M γ (fun _ => π) N 0 y - V y| ≤ γ ^ N * ‖V‖ := fun y =>
    (dist_le_pi_dist _ _ y).trans hd
  calc _ ≤ γ * (γ ^ N * ‖V‖) := abs_qValue_sub_le hM hγ0 hpt s a
    _ = _ := by ring

/-- **A greedy policy in the class.** If the class contains a policy greedy for `V^π`, every
chosen policy has loss at most `2 ε + 2 b` on the event of the theorem. -/
example [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (ρ : S → ℝ) {J : Type*}
    [Fintype J] (pol : J → S → A) (k₀ : J)
    (hk₀ : pol k₀ = greedy M γ (policyValue M γ hM hγ0 hγ1 π)) (Qt : S → A → ℝ) {q b : ℝ}
    (hb : ∀ s a, |Qt s a - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a| ≤ b) {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {N : ℕ} {Y : Fin N → Ω → S × (A → ℝ)}
    (hY : ∀ i, Measurable (Y i)) (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i s, P.real {ω | (Y i ω).1 = s} = ρ s)
    (hq : ∀ i ω a, 0 ≤ (Y i ω).2 a ∧ (Y i ω).2 a ≤ q)
    (hmean : ∀ i s a, ∫ ω, (if (Y i ω).1 = s then (Y i ω).2 a else 0) ∂P = ρ s * Qt s a)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J * Real.exp (-2 * N * ε ^ 2 / q ^ 2) ≤ P.real E ∧
      ∀ ω ∈ E, ∀ khat, (∀ k, (1 / N : ℝ) * ∑ i, (Y i ω).2 (pol k (Y i ω).1) ≤
          (1 / N : ℝ) * ∑ i, (Y i ω).2 (pol khat (Y i ω).1)) →
        ∑ s, ρ s * (bellman M γ (policyValue M γ hM hγ0 hγ1 π) s -
          qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (pol khat s)) ≤ 2 * ε + 2 * b := by
  obtain ⟨E, hE, hPE, hmin⟩ := classificationPolicyIteration_spec hM hγ0 hγ1 π ρ pol Qt hb hY
    hind hlaw hq hmean ε hε
  refine ⟨E, hE, hPE, fun ω hω khat hk => ?_⟩
  have h := (hmin ω hω khat hk k₀).1
  simp only [hk₀, qValue_greedy, sub_self, mul_zero, Finset.sum_const_zero, zero_add] at h
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.ClassificationPolicyIteration
