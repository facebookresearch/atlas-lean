/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIterationLp

/-!
# Tests for the $L_p$ performance bounds of approximate value iteration

* Exact value iteration, $V_{n+1} = T V_n$, has errors $0$: when $C(\mu)$ is finite, the greedy
  policies are asymptotically optimal in the supremum norm.
* With $\gamma = 1/2$ the factor $2\gamma/(1-\gamma)^2$ is $4$, so the weighted bound reads
  $4 C_2(\nu, \mu)^{1/p} \varepsilon$.

Both examples assume a finite stochastic process, greedy policies and $p \ge 1$; the first also
assumes the exact iterates and a finite $C(\mu)$, the second errors of norm at most
$\varepsilon$ and a finite $C_2(\nu, \mu)$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationLp

open Filter Convexity Cslib.Algorithms.Lean.MarkovDecision

/-- Exact value iteration: the errors vanish, and the limit superior of the sup-norm losses of the
greedy policies is at most $0$. The example assumes a stochastic process, greedy policies, exact
iterates and a finite transition concentration coefficient. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ}
    (hp : 1 ≤ p) (μ : StdSimplex ℝ S) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n))
    (hV : ∀ n, V (n + 1) = bellman M γ (V n))
    (hC : transitionConcentrationCoefficient M hM μ ≠ ⊤) :
    limsup (fun n ↦ dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π n)))
      atTop ≤ 0 := by
  have hε : ∀ n, (∑ s, μ.weights s * |V (n + 1) s - bellman M γ (V n) s| ^ p) ^ (1 / p) ≤ 0 := by
    intro n
    have hp0 : p ≠ 0 := by linarith
    simp [hV n, Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
  have h := (lp_optimalValue_sub_policyValue_approxVI_le hM hγ0 hγ1 hp μ μ V π hπ hε).1 hC
  simpa using h

/-- With $\gamma = 1/2$, the weighted bound is $4 C_2(\nu, \mu)^{1/p} \varepsilon$. The example
assumes a stochastic process, greedy policies, errors at most $\varepsilon$ in the weighted norm
and a finite second-order coefficient. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {p : ℝ} (hp : 1 ≤ p) (μ ν : StdSimplex ℝ S)
    (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M (1 / 2) (π n) (V n) = bellman M (1 / 2) (V n)) {ε : ℝ}
    (hε : ∀ n, (∑ s, μ.weights s * |V (n + 1) s - bellman M (1 / 2) (V n) s| ^ p) ^ (1 / p) ≤ ε)
    (hC2 : secondOrderConcentration M (1 / 2) ν μ ≠ ⊤) :
    limsup (fun n ↦ (∑ s, ν.weights s *
        |optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s -
          policyValue M (1 / 2) hM (by norm_num) (by norm_num) (π n) s| ^ p) ^ (1 / p)) atTop ≤
      4 * (secondOrderConcentration M (1 / 2) ν μ).toReal ^ (1 / p) * ε := by
  have h := (lp_optimalValue_sub_policyValue_approxVI_le hM (γ := 1 / 2) (by norm_num)
    (by norm_num) hp μ ν V π hπ hε).2 hC2
  convert h using 2
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateValueIterationLp
