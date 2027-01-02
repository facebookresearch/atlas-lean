/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SimplexPolicyIteration

/-!
# Tests for Simplex policy iteration

With one state the factor of the bound is $\gamma$; and with admissible sets the sum of the value
errors does not grow along a step. The examples assume a stochastic Markov decision process with
finitely many states and a nonempty finite set of actions, $0 \le \gamma < 1$, nonempty admissible
sets and a Simplex step from an admissible policy; the second also takes the greatest admissible
values, which exist.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.SimplexPolicyIteration

variable {A : Type*} [Fintype A] [Nonempty A] {γ : ℝ}

/-- With one state and one action set, the value error is multiplied by at most $\gamma$. -/
example (M : MDP Unit A ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Q : UCT.Menu Unit A) (hQ : ∀ s, Q.actions s = univ) {π π' : Unit → A}
    (h : IsSimplexSwitch M γ hM hγ0 hγ1 Q π π') :
    optimalValue M γ hM hγ0 hγ1 () - policyValue M γ hM hγ0 hγ1 π' () ≤
      γ * (optimalValue M γ hM hγ0 hγ1 () - policyValue M γ hM hγ0 hγ1 π ()) := by
  have := sum_optimalValue_sub_policyValue_le_of_isSimplexSwitch hM hγ0 hγ1 Q hQ h
  simpa using this

/-- With admissible sets, the sum of value errors does not grow along a step. -/
example {S : Type*} [Fintype S] (M : MDP S A ℝ) (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : UCT.Menu S A) {V : S → ℝ}
    (hV : ∀ s, IsGreatest {x | ∃ π : S → A, (∀ s, π s ∈ P.actions s) ∧
      policyValue M γ hM hγ0 hγ1 π s = x} (V s))
    {π π' : S → A} (hπ : ∀ s, π s ∈ P.actions s) (h : IsSimplexSwitch M γ hM hγ0 hγ1 P π π') :
    ∑ s, (V s - policyValue M γ hM hγ0 hγ1 π' s) ≤
      ∑ s, (V s - policyValue M γ hM hγ0 hγ1 π s) := by
  have key := sum_sub_policyValue_le_of_isSimplexSwitch hM hγ0 hγ1 P hV hπ h
  have hE : 0 ≤ ∑ s, (V s - policyValue M γ hM hγ0 hγ1 π s) :=
    sum_nonneg fun s _ => sub_nonneg.2 ((hV s).2 ⟨π, hπ, rfl⟩)
  have hc : 0 ≤ (1 - γ) / Fintype.card S := div_nonneg (by linarith) (Nat.cast_nonneg _)
  nlinarith

end CSLibExtTest.Algorithms.Lean.MDP.SimplexPolicyIteration
