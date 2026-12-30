/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Value iteration is not strongly polynomial

Value iteration from $V_0 = 0$ computes $V_{j+1} = T V_j$, and a policy greedy for $V_j$ is
optimal once $j$ is large enough. The number of iterations needed is not bounded by any function
of the numbers of states and actions and of the discount factor.

* `valueIteration_greedy_not_optimal`: for every $0 < \gamma < 1$ and $N$, a process with $3$
  states and $2$ actions, with transition probabilities $0$ and $1$ and rewards $0$, $1$ and
  $\gamma(1 - \gamma^N)/(1 - \gamma)$, on which no policy greedy for $V_j$ with $j < N$ is optimal,
  and every policy greedy for $V_j$ with $j > N$ is.

## References

* [E. A. Feinberg and J. Huang, *The value iteration algorithm is not strongly polynomial for
  discounted dynamic programming* (§2)][feinberg2014value]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

-- The process of Feinberg and Huang with rational data: from state `0`, action `0` moves to the
-- absorbing state `2` (reward `1` per step) with reward `0`, and action `1` moves to the absorbing
-- state `1` (reward `0`) with reward `γ (1 - γ ^ N) / (1 - γ)`.
private noncomputable def fhMDP (γ : ℝ) (N : ℕ) : MDP (Fin 3) (Fin 2) ℝ :=
  ⟨fun s a => if s = 0 then (if a = 1 then γ * (1 - γ ^ N) / (1 - γ) else 0)
      else if s = 2 then 1 else 0,
    fun s a y => if s = 0 then
      (if a = 1 then (if y = 1 then 1 else 0) else (if y = 2 then 1 else 0))
      else if y = s then 1 else 0⟩

-- The process is stochastic.
private lemma fhMDP_stochastic (γ : ℝ) (N : ℕ) : (fhMDP γ N).Stochastic :=
  ⟨fun s a y => by simp only [fhMDP]; split_ifs <;> norm_num,
    fun s a => by fin_cases s <;> fin_cases a <;> simp [fhMDP]⟩

-- The maximum over the two actions.
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _)))

-- The action values of a function `V` on the states.
private lemma fhMDP_qValue (γ : ℝ) (N : ℕ) (V : Fin 3 → ℝ) :
    qValue (fhMDP γ N) γ V 0 0 = γ * V 2 ∧
      qValue (fhMDP γ N) γ V 0 1 = γ * (1 - γ ^ N) / (1 - γ) + γ * V 1 ∧
      (∀ a, qValue (fhMDP γ N) γ V 1 a = γ * V 1) ∧
      ∀ a, qValue (fhMDP γ N) γ V 2 a = 1 + γ * V 2 := by
  refine ⟨?_, ?_, fun a => ?_, fun a => ?_⟩ <;>
    simp [qValue, fhMDP, Finset.sum_ite_eq']

-- The value iterates from `0` at the absorbing states.
private lemma fhMDP_valueIteration {γ : ℝ} (hγ1 : γ < 1) (N : ℕ) :
    ∀ j, valueIteration (fhMDP γ N) γ j 0 1 = 0 ∧
      valueIteration (fhMDP γ N) γ j 0 2 = (1 - γ ^ j) / (1 - γ) := by
  intro j
  induction j with
  | zero => simp [valueIteration]
  | succ j ih =>
    have e : valueIteration (fhMDP γ N) γ (j + 1) 0 =
        bellman (fhMDP γ N) γ (valueIteration (fhMDP γ N) γ j 0) :=
      Function.iterate_succ_apply' _ _ _
    obtain ⟨-, -, h1, h2⟩ := fhMDP_qValue γ N (valueIteration (fhMDP γ N) γ j 0)
    rw [e]
    refine ⟨?_, ?_⟩
    · change univ.sup' univ_nonempty _ = _
      rw [sup'_fin_two, h1, h1, ih.1, max_self, mul_zero]
    · change univ.sup' univ_nonempty _ = _
      rw [sup'_fin_two, h2, h2, ih.2, max_self]
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
      ring


-- The value of a deterministic policy, which depends only on its action at state `0`.
private lemma fhMDP_policyValue {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ)
    (σ : Fin 3 → Fin 2) :
    policyValue (fhMDP γ N) γ (fhMDP_stochastic γ N) hγ0.le hγ1 σ = fun s => if s = 0 then
      (if σ 0 = 1 then γ * (1 - γ ^ N) / (1 - γ) else γ / (1 - γ))
      else if s = 1 then 0 else 1 / (1 - γ) := by
  have hne : (1 : ℝ) - γ ≠ 0 := by linarith
  set W : Fin 3 → ℝ := fun s => if s = 0 then
    (if σ 0 = 1 then γ * (1 - γ ^ N) / (1 - γ) else γ / (1 - γ))
    else if s = 1 then 0 else 1 / (1 - γ) with hW
  have hfix : policyBellman (fhMDP γ N) γ σ W = W := by
    funext s
    change qValue (fhMDP γ N) γ W s (σ s) = W s
    obtain ⟨h0, h1, h2, h3⟩ := fhMDP_qValue γ N W
    fin_cases s
    · have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases key (σ 0) with h | h
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [h, h0]
        simp [hW, h]
        field_simp
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [h, h1]
        simp [hW, h]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [h2]
      simp [hW]
    · change qValue (fhMDP γ N) γ W 2 (σ 2) = W 2
      rw [h3]
      simp [hW]
      field_simp
      ring
  exact (eq_policyValue_of_policyBellman_eq (fhMDP_stochastic γ N) hγ0.le hγ1 σ hfix).symm

-- The optimal value.
private lemma fhMDP_optimalValue {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) :
    optimalValue (fhMDP γ N) γ (fhMDP_stochastic γ N) hγ0.le hγ1 =
      fun s => if s = 0 then γ / (1 - γ) else if s = 1 then 0 else 1 / (1 - γ) := by
  have hne : (1 : ℝ) - γ ≠ 0 := by linarith
  have hpos : (0 : ℝ) < 1 - γ := by linarith
  set W : Fin 3 → ℝ := fun s => if s = 0 then γ / (1 - γ) else if s = 1 then 0 else 1 / (1 - γ)
    with hW
  have hfix : bellman (fhMDP γ N) γ W = W := by
    funext s
    change univ.sup' univ_nonempty _ = W s
    rw [sup'_fin_two]
    obtain ⟨h0, h1, h2, h3⟩ := fhMDP_qValue γ N W
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [h0, h1]
      have hr : γ * (1 - γ ^ N) / (1 - γ) ≤ γ / (1 - γ) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        nlinarith [pow_pos hγ0 N]
      simp only [hW]
      norm_num
      rw [max_eq_left]
      · field_simp
      · field_simp
        field_simp at hr
        linarith
    · simp only [Fin.mk_one, Fin.isValue]
      rw [h2, h2]
      simp [hW]
    · change max (qValue (fhMDP γ N) γ W 2 0) (qValue (fhMDP γ N) γ W 2 1) = W 2
      rw [h3, h3, max_self]
      simp [hW]
      field_simp
      ring
  exact (eq_optimalValue_of_bellman_eq (fhMDP_stochastic γ N) hγ0.le hγ1 hfix).symm

/-- **Value iteration can need arbitrarily many steps to find an optimal policy.** Let
$0 < \gamma < 1$ and $N \in \mathbb{N}$. There is a Markov decision process with $3$ states and $2$
actions, whose transition probabilities are $0$ or $1$ and whose rewards are $0$, $1$ or
$\gamma(1 - \gamma^N)/(1 - \gamma)$, with the following property. Let $V_0 = 0$,
$V_{j+1}(s) = \max_a Q_{V_j}(s, a)$ with $Q_V(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)$,
and call a deterministic policy $\sigma$ greedy for $V_j$ if $Q_{V_j}(s, \sigma(s)) = V_{j+1}(s)$
for every state $s$. A policy is optimal if its expected discounted reward, with discount factor
$\gamma$, is the largest possible from every state. Then:

1. for every $j < N$, no policy that is greedy for $V_j$ is optimal;
2. for every $j > N$, every policy that is greedy for $V_j$ is optimal.

Source: [E. A. Feinberg and J. Huang, *The value iteration algorithm is not strongly polynomial
for discounted dynamic programming* (§2, pp. 1–3)][feinberg2014value], by the argument of
§2.2 there, with the reward $\gamma(1 - \gamma^N)/(1 - \gamma)$ in place of
$\beta(1 - e^{-M})/(1 - \beta)$. -/
theorem valueIteration_greedy_not_optimal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) :
    ∃ (M : MDP (Fin 3) (Fin 2) ℝ) (hM : M.Stochastic),
      (∀ s a, M.reward s a = 0 ∨ M.reward s a = 1 ∨
        M.reward s a = γ * (1 - γ ^ N) / (1 - γ)) ∧
      (∀ s a y, M.prob s a y = 0 ∨ M.prob s a y = 1) ∧
      (∀ j < N, ∀ σ : Fin 3 → Fin 2, (∀ s, qValue M γ (valueIteration M γ j 0) s (σ s) =
          bellman M γ (valueIteration M γ j 0) s) →
        policyValue M γ hM hγ0.le hγ1 σ ≠ optimalValue M γ hM hγ0.le hγ1) ∧
      ∀ j, N < j → ∀ σ : Fin 3 → Fin 2, (∀ s, qValue M γ (valueIteration M γ j 0) s (σ s) =
          bellman M γ (valueIteration M γ j 0) s) →
        policyValue M γ hM hγ0.le hγ1 σ = optimalValue M γ hM hγ0.le hγ1 := by
  have hpos : (0 : ℝ) < 1 - γ := by linarith
  have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  -- The two action values at state `0` after `j` steps.
  have hq : ∀ j, qValue (fhMDP γ N) γ (valueIteration (fhMDP γ N) γ j 0) 0 0 =
        γ * ((1 - γ ^ j) / (1 - γ)) ∧
      qValue (fhMDP γ N) γ (valueIteration (fhMDP γ N) γ j 0) 0 1 =
        γ * (1 - γ ^ N) / (1 - γ) := by
    intro j
    obtain ⟨h0, h1, -, -⟩ := fhMDP_qValue γ N (valueIteration (fhMDP γ N) γ j 0)
    obtain ⟨v1, v2⟩ := fhMDP_valueIteration hγ1 N j
    rw [h0, h1, v1, v2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨fhMDP γ N, fhMDP_stochastic γ N, fun s a => ?_, fun s a y => ?_, ?_, ?_⟩
  · simp only [fhMDP]; split_ifs <;> simp
  · simp only [fhMDP]; split_ifs <;> simp
  · intro j hj σ hσ heq
    have hlt : γ ^ N < γ ^ j := pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 hj
    have h0 := hσ 0
    change _ = univ.sup' univ_nonempty _ at h0
    rw [sup'_fin_two, (hq j).1, (hq j).2] at h0
    have hgap : γ * ((1 - γ ^ j) / (1 - γ)) < γ * (1 - γ ^ N) / (1 - γ) := by
      rw [mul_div_assoc']
      exact div_lt_div_of_pos_right (by nlinarith) hpos
    rcases key (σ 0) with h | h
    · rw [h, (hq j).1] at h0
      linarith [le_max_right (γ * ((1 - γ ^ j) / (1 - γ))) (γ * (1 - γ ^ N) / (1 - γ))]
    · have hv := congrFun (fhMDP_policyValue hγ0 hγ1 N σ) 0
      rw [heq, fhMDP_optimalValue hγ0 hγ1 N] at hv
      simp only [h, ↓reduceIte] at hv
      have : γ * (1 - γ ^ N) / (1 - γ) < γ / (1 - γ) :=
        div_lt_div_of_pos_right (by nlinarith [pow_pos hγ0 N]) hpos
      linarith
  · intro j hj σ hσ
    have hlt : γ ^ j < γ ^ N := pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 hj
    have h0 := hσ 0
    change _ = univ.sup' univ_nonempty _ at h0
    rw [sup'_fin_two, (hq j).1, (hq j).2] at h0
    have hgap : γ * (1 - γ ^ N) / (1 - γ) < γ * ((1 - γ ^ j) / (1 - γ)) := by
      rw [mul_div_assoc']
      exact div_lt_div_of_pos_right (by nlinarith) hpos
    have hσ0 : σ 0 = 0 := by
      rcases key (σ 0) with h | h
      · exact h
      · rw [h, (hq j).2] at h0
        linarith [le_max_left (γ * ((1 - γ ^ j) / (1 - γ))) (γ * (1 - γ ^ N) / (1 - γ))]
    rw [fhMDP_policyValue hγ0 hγ1 N σ, fhMDP_optimalValue hγ0 hγ1 N]
    funext s
    simp [hσ0]

end Cslib.Algorithms.Lean.MarkovDecision
