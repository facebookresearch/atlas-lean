/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GenerativeModelIterates
import Mathlib.Tactic

/-!
# Tests for Q-value iteration and policy iteration from a generative model

* With $\gamma = 1/2$ and $\varepsilon = 1/2$, $k = 3$ iterations suffice:
  $2 \gamma^3 \le \varepsilon(1 - \gamma)$, from $\lceil \log 8 / \log 2 \rceil = 3$.
* With $\gamma = 1/2$, Q-value iteration from $0$ is within $2^{1 - k}$ of $Q^*$ after $k$ steps.
* With $\gamma = 1/2$, the action values of the $k$-th policy of policy iteration are within
  $2^{-k}$ of $Q^*$.

The last two examples assume a stochastic Markov decision process with rewards in $[0, 1]$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelIterates

open Cslib.Algorithms.Lean.MarkovDecision CSLibExt.Algorithms.Lean.MDP.GenerativeModelIterates

/-- With $\gamma = 1/2$ and $\varepsilon = 1/2$, $k = 3$ iterations suffice. -/
example : 2 * (1 / 2 : ℝ) ^ 3 ≤ 1 / 2 * (1 - 1 / 2) := by
  refine two_mul_pow_le_of_le_ceil (by norm_num) (by norm_num) (by norm_num) ?_
  have h : Real.log (2 / (1 / 2 * (1 - 1 / 2))) / Real.log (1 / (1 / 2)) = 3 := by
    rw [show (2 : ℝ) / (1 / 2 * (1 - 1 / 2)) = 2 ^ 3 by norm_num,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.log_pow]
    field_simp
    push_cast
    ring
  rw [h]
  norm_num

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

/-- With $\gamma = 1/2$, Q-value iteration from $0$ is within $2^{1 - k}$ of $Q^*$. -/
example (hM : M.Stochastic) (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (k : ℕ) :
    ‖(qBellman M (1 / 2))^[k] 0 - optimalQ M (1 / 2) hM (by norm_num) (by norm_num)‖ ≤
      2 * (1 / 2) ^ k := by
  have h := norm_qBellman_iterate_sub_optimalQ_le hM (γ := 1 / 2) (by norm_num) (by norm_num)
    hr01 (Q₀ := 0) (fun _ => ⟨le_rfl, by norm_num⟩) k
  refine h.trans (le_of_eq ?_)
  ring

/-- With $\gamma = 1/2$, the action values of the $k$-th policy of policy iteration are within
$2^{-k}$ of $Q^*$. -/
example (hM : M.Stochastic) (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (π₀ : S → A)
    (k : ℕ) :
    ‖optimalQ M (1 / 2) hM (by norm_num) (by norm_num) - fun p => qValue M (1 / 2)
      (policyValue M (1 / 2) hM (by norm_num) (by norm_num)
        (policyIteration hM (γ := 1 / 2) (by norm_num) (by norm_num) k π₀)) p.1 p.2‖ ≤
        (1 / 2) ^ k := by
  have h := norm_optimalQ_sub_qValue_policyIteration_le hM (γ := 1 / 2) (by norm_num)
    (by norm_num) hr01 π₀ k
  refine h.trans (le_of_eq ?_)
  ring

end CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelIterates
