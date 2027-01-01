/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.UncorrectedReturns
public import CSLibExtTest.Algorithms.Lean.MDP.StochasticQBellmanTests

/-!
# Tests for what n-step returns learn from another policy's data

The tests use the one-state process with two actions paying $1$ and $0$, and the two-state process
of the tests of the Bellman operator of a stochastic policy, where the action names the next state
and the action true pays $1$.

* One state, $\gamma = 9/10$: the one-step fixed points are the action value of $\pi$ and the
  optimal action value, for all policies $\mu$ and $\pi$.
* One state, $\gamma = 9/10$, $\mu = \pi$: the five-step fixed point is the action value of $\pi$.
* One state, $\gamma = 9/10$, $\mu$ picking each action with probability $1/2$ and $\pi$ the first
  action: at the first action $Q_1 = 10$, $Q_5 = 254755/40951$ and the action value of $\mu$ is
  $11/2$.
* Two states, $\gamma = 1/2$, $\mu$ uniform: $Q^*_4 \le Q^*_2 \le Q^*$.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UncorrectedReturnsTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.UncorrectedReturns
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticQBellmanTest

/-- For the one-state process with two actions paying $1$ and $0$ and $\gamma = 9/10$, the one-step
fixed points are the action value of $\pi$ and the optimal action value, for all stationary
stochastic policies $\mu$ and $\pi$. -/
theorem one_step (μ π : StochasticPolicy Unit (Fin 2)) :
    uncorrectedValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) μ π le_rfl =
        Function.uncurry (stochQValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) π) ∧
      uncorrectedMaxValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) μ le_rfl =
        optimalQ coin (9 / 10) coin_stochastic (by norm_num) (by norm_num) :=
  ⟨(exact_cases coin_stochastic _ _ μ π le_rfl).1,
    (exact_cases coin_stochastic _ _ μ π le_rfl).2.1⟩

/-- For the one-state process with $\gamma = 9/10$ and $\mu = \pi$, the fixed point of the
uncorrected five-step operator is the action value of $\pi$. -/
theorem same_policy (π : StochasticPolicy Unit (Fin 2)) :
    uncorrectedValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) π π
        (show 1 ≤ 5 by norm_num) =
      Function.uncurry (stochQValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) π) :=
  (exact_cases coin_stochastic _ _ π π (show 1 ≤ 5 by norm_num)).2.2

/-- For the one-state process with $\gamma = 9/10$, the data policy that picks each action with
probability $1/2$ and the target policy that always picks the first action, at the first action
$Q_1 = 10$, $Q_5 = 254755/40951$, and the action value of the data policy is $11/2$. -/
theorem coin_numbers :
    uncorrectedValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) halfHalf
        (StochasticPolicy.ofDet fun _ => 0) le_rfl ((), 0) = 10 ∧
      uncorrectedValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) halfHalf
        (StochasticPolicy.ofDet fun _ => 0) (show 1 ≤ 5 by norm_num) ((), 0) =
        254755 / 40951 ∧
      stochQValue coin_stochastic (γ := 9 / 10) (by norm_num) (by norm_num) halfHalf () 0 =
        11 / 2 := by
  obtain ⟨h1, -⟩ := one_state_example (γ := 9 / 10) (by norm_num) (by norm_num) (n := 1) le_rfl
  obtain ⟨h5, -, -, hμ, -⟩ :=
    one_state_example (γ := 9 / 10) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    norm_num [coin]
  · rw [h5]
    norm_num [coin]
  · rw [hμ]
    norm_num [coin]

/-- For the two-state process where the action names the next state and the action true pays $1$,
with $\gamma = 1/2$ and the uniform data policy, $Q^*_4 \le Q^*_2 \le Q^*$. -/
theorem two_against_four :
    let hM := StochasticQBellmanTest.chain_stochastic
    uncorrectedMaxValue hM (γ := 1 / 2) (by norm_num) (by norm_num) uniform
        (show 1 ≤ 4 by norm_num) ≤
      uncorrectedMaxValue hM (γ := 1 / 2) (by norm_num) (by norm_num) uniform
        (show 1 ≤ 2 by norm_num) ∧
    uncorrectedMaxValue hM (γ := 1 / 2) (by norm_num) (by norm_num) uniform
        (show 1 ≤ 2 by norm_num) ≤
      optimalQ StochasticQBellmanTest.chain (1 / 2) hM (by norm_num) (by norm_num) := by
  intro hM
  have h := fewer_choices hM (γ := 1 / 2) (by norm_num) (by norm_num) uniform
    (show 1 ≤ 2 by norm_num) (show 1 ≤ 4 by norm_num)
  exact ⟨h.2 ⟨2, rfl⟩, h.1⟩

end Cslib.Algorithms.Lean.MarkovDecision.UncorrectedReturnsTest
