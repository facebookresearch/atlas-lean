/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.VTraceContraction

/-!
# Tests for the contraction of the V-trace operator

* On policy, with $\pi = \mu$ and $\bar\rho \ge 1$, the mean of $\rho_0$ is $1$ at every state.
* So the on-policy V-trace operator is Lipschitz with constant $\gamma$ in the sup distance.

The examples assume a stochastic finite Markov decision process and $\bar\rho \ge 1$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.VTraceContraction

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.VTrace
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]

/-- On policy with $\bar\rho \ge 1$ the mean of $\rho_0$ is $1$. -/
example (rhobar : ℝ) (hρ : 1 ≤ rhobar) (μ : StochasticPolicy S A) (x : S) :
    rhoMean rhobar μ μ x = 1 := by
  rw [rhoMean, ← μ.sum_prob x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (μ.prob_nonneg x a).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [truncatedRatio_self hρ μ h, mul_one]

/-- On policy with $\bar\rho \ge 1$ the V-trace operator is Lipschitz with constant $\gamma$. -/
example (P : Parameters) (hρ : 1 ≤ P.rhoBar) {M : MDP S A ℝ} (hM : M.Stochastic)
    (μ : StochasticPolicy S A) (V₁ V₂ : S → ℝ) :
    dist (operator P M hM μ μ V₁) (operator P M hM μ μ V₂) ≤ P.discount * dist V₁ V₂ := by
  have h := dist_operator_le P hM μ μ (β := 1) le_rfl (fun x => by
    rw [rhoMean, ← μ.sum_prob x]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (μ.prob_nonneg x a).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [truncatedRatio_self hρ μ h, mul_one]) V₁ V₂
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.VTraceContraction
