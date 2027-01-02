/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HowardContraction

/-!
# Tests for the contraction of Howard's policy iteration

The examples assume a stochastic Markov decision process with finitely many states, a nonempty
finite set of actions, $0 \le \gamma < 1$ and nonempty admissible action sets. Two steps of Howard's
rule from an admissible policy contract the distance to the optimal admissible value by $\gamma^2$;
with $\gamma = 0$ one step reaches it; and with one set of actions the improvement step of
`PolicyIteration`, which is greedy for $V^\pi$, contracts the distance to the optimal value by
$\gamma$.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.HowardContraction

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : UCT.Menu S A)

/-- Two steps of Howard's rule from an admissible policy multiply the error by at most
$\gamma^2$. -/
example {V : S → ℝ} (hV : ∀ s, IsGreatest {x | ∃ σ : S → A, (∀ s, σ s ∈ P.actions s) ∧
      policyValue M γ hM hγ0 hγ1 σ s = x} (V s))
    {π₀ π₁ π₂ : S → A} (h₀ : ∀ s, π₀ s ∈ P.actions s)
    (h₁ : IsHowardSwitch M γ hM hγ0 hγ1 P π₀ π₁) (h₂ : IsHowardSwitch M γ hM hγ0 hγ1 P π₁ π₂) :
    ‖V - policyValue M γ hM hγ0 hγ1 π₂‖ ≤ γ ^ 2 * ‖V - policyValue M γ hM hγ0 hγ1 π₀‖ := by
  have hπ₁ := (policyValue_le_of_switch hM hγ0 hγ1 P h₀ (Or.inl h₁)).1
  have a := norm_sub_policyValue_le_of_isHowardSwitch hM hγ0 hγ1 P hV h₀ h₁
  have b := norm_sub_policyValue_le_of_isHowardSwitch hM hγ0 hγ1 P hV hπ₁ h₂
  calc _ ≤ γ * ‖V - policyValue M γ hM hγ0 hγ1 π₁‖ := b
    _ ≤ γ * (γ * ‖V - policyValue M γ hM hγ0 hγ1 π₀‖) := mul_le_mul_of_nonneg_left a hγ0
    _ = _ := by ring

/-- At discount factor $\gamma = 0$, one step of Howard's rule from an admissible policy reaches the
optimal admissible value. -/
example (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) < 1) {V : S → ℝ}
    (hV : ∀ s, IsGreatest {x | ∃ σ : S → A, (∀ s, σ s ∈ P.actions s) ∧
      policyValue M 0 hM h0 h1 σ s = x} (V s))
    {π π' : S → A} (hπ : ∀ s, π s ∈ P.actions s) (h : IsHowardSwitch M 0 hM h0 h1 P π π') :
    policyValue M 0 hM h0 h1 π' = V := by
  have := norm_sub_policyValue_le_of_isHowardSwitch hM h0 h1 P hV hπ h
  rw [zero_mul] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm

/-- With one set of actions, the improvement step of policy iteration multiplies the error by at most
$\gamma$. -/
example (π : S → A) :
    ‖optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (improve hM hγ0 hγ1 π)‖ ≤
      γ * ‖optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 π‖ :=
  norm_optimalValue_sub_policyValue_le hM hγ0 hγ1 π _ (policyBellman_greedy _)

end CSLibExtTest.Algorithms.Lean.MDP.HowardContraction
