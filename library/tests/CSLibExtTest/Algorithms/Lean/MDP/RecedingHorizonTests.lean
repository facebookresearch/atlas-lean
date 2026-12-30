/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RecedingHorizon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for replanning with a receding horizon

* With rewards in $[0, 1]$, a policy greedy for the optimal value over $0$ steps, that is for the
  immediate reward, loses at most $\gamma / (1 - \gamma)$.
* With all rewards equal, every policy greedy for the optimal value over $H$ steps is optimal.
* With the discount $0$, every policy greedy for the optimal value over $H$ steps is optimal.
* The chain process with $H = 1$ and $\gamma = 1/2$: the policy that goes loses exactly $1/2$ at
  the start.
* The process with a delayed bonus and $\gamma = 1/2$: the policy that goes in every state is
  greedy for the optimal value over $1$ step, its value at the start is $13/8$, and it loses $3/8$
  there.

The first three examples assume a process with transition probabilities, $0 \le \gamma < 1$ (the
third one $\gamma = 0$), rewards in the stated range and a policy greedy for the optimal value
over $H$ steps; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RecedingHorizon

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon
open Cslib.Algorithms.Lean.MarkovDecision.RecedingHorizon

/-- With rewards in $[0, 1]$, a policy greedy for the optimal value over $0$ steps loses at most
$\gamma / (1 - \gamma)$ in every state. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (h0 : ∀ s x, 0 ≤ M.reward s x)
    (h1 : ∀ s x, M.reward s x ≤ 1) (π : S → A)
    (hπ : policyBellman M γ π (finiteHorizonValue M γ 0) =
      bellman M γ (finiteHorizonValue M γ 0)) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s ≤ policyValue M γ hM hγ0 hγ1 π s + γ / (1 - γ) := by
  have h := optimalValue_le_policyValue_add hM hγ0 hγ1 h0 h1 0 π hπ s
  simpa using h

/-- With all rewards equal to a real number $a$, every policy greedy for the optimal value over
$H$ steps has the optimal value. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {a : ℝ} (ha : ∀ s x, M.reward s x = a)
    (H : ℕ) (π : S → A)
    (hπ : policyBellman M γ π (finiteHorizonValue M γ H) =
      bellman M γ (finiteHorizonValue M γ H)) :
    policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  funext s
  have h := optimalValue_le_policyValue_add hM hγ0 hγ1 (fun s x => (ha s x).ge)
    (fun s x => (ha s x).le) H π hπ s
  have h' := policyValue_le_optimalValue hM hγ0 hγ1 π s
  simp only [sub_self, mul_zero, zero_div, add_zero] at h
  linarith

/-- With the discount $0$ and rewards in $[a, b]$, every policy greedy for the optimal value over
$H$ steps has the optimal value. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {a b : ℝ} (ha : ∀ s x, a ≤ M.reward s x) (hb : ∀ s x, M.reward s x ≤ b)
    (H : ℕ) (π : S → A)
    (hπ : policyBellman M 0 π (finiteHorizonValue M 0 H) =
      bellman M 0 (finiteHorizonValue M 0 H)) :
    policyValue M 0 hM le_rfl zero_lt_one π = optimalValue M 0 hM le_rfl zero_lt_one := by
  funext s
  have h := optimalValue_le_policyValue_add hM le_rfl zero_lt_one ha hb H π hπ s
  have h' := policyValue_le_optimalValue hM le_rfl zero_lt_one π s
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, zero_div, add_zero] at h
  linarith

/-- In the chain process with $H = 1$ and $\gamma = 1/2$, the policy that goes in every state
loses exactly $1/2$ at the start. -/
example :
    optimalValue (chainMDP 1) (1 / 2) (chainMDP_stochastic 1) (by norm_num) (by norm_num) 0 =
      policyValue (chainMDP 1) (1 / 2) (chainMDP_stochastic 1) (by norm_num) (by norm_num)
        (fun _ => true) 0 + 1 / 2 := by
  rw [(chainMDP_loss 1 (γ := 1 / 2) (by norm_num) (by norm_num)).2]
  norm_num

-- The Bellman operator with two actions takes the larger of the two one-step values.
private lemma bellman_bool {S : Type*} [Fintype S] (M : MDP S Bool ℝ) (γ : ℝ) (V : S → ℝ)
    (s : S) : bellman M γ V s = max (qValue M γ V s false) (qValue M γ V s true) := by
  apply le_antisymm
  · exact sup'_le _ _ fun x _ => by cases x <;> simp
  · exact max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _))

/-- In the process with a delayed bonus and $\gamma = 1/2$, the policy that goes in every state is
greedy for the optimal value over $1$ step, its value at the start is $13/8$, and it loses $3/8$
there. -/
example :
    policyBellman delayedBonusMDP (1 / 2) (fun _ => true)
        (finiteHorizonValue delayedBonusMDP (1 / 2) 1) =
      bellman delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 1) ∧
    policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
      (fun _ => true) 0 = 13 / 8 ∧
    optimalValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num) (by norm_num)
      0 = policyValue delayedBonusMDP (1 / 2) delayedBonusMDP_stochastic (by norm_num)
        (by norm_num) (fun _ => true) 0 + 3 / 8 := by
  have hV : finiteHorizonValue delayedBonusMDP (1 / 2) 1 = ![1, 13 / 4, 0] := by
    funext s
    rw [finiteHorizonValue_succ, bellman_bool]
    fin_cases s <;> simp [qValue, delayedBonusMDP, finiteHorizonValue_zero]
  have hg : policyBellman delayedBonusMDP (1 / 2) (fun _ => true)
      (finiteHorizonValue delayedBonusMDP (1 / 2) 1) =
      bellman delayedBonusMDP (1 / 2) (finiteHorizonValue delayedBonusMDP (1 / 2) 1) := by
    funext s
    rw [hV, bellman_bool]
    fin_cases s
    · simp [policyBellman, qValue, delayedBonusMDP, Fin.sum_univ_three]
      norm_num
    all_goals simp [policyBellman, qValue, delayedBonusMDP, Fin.sum_univ_three]
  obtain ⟨h2, -, h3, -⟩ := delayedBonusMDP_horizons (fun _ => true)
  have hloss := h3 hg
  refine ⟨hg, ?_, hloss⟩
  rw [h2] at hloss
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.RecedingHorizon
