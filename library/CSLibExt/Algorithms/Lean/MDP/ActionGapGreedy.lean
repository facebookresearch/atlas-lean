/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIteration

/-!
# Greedy policies are exactly optimal within half the action gap

Let `V*` be the optimal value of a finite Markov decision process with discount `0 ≤ γ < 1`,
and `q*(s, a)` the action values of `V*`. An action gap `Δ` separates the optimal actions from
the others: every `q*(s, a)` either equals `V*(s)` or is at most `V*(s) - Δ`. If a value
estimate `V` satisfies `2 γ ‖V - V*‖∞ < Δ`, then every policy greedy for `V` is optimal, not
merely near-optimal: its value is `V*`. In particular, the greedy policy of the `k`-th
value-iteration iterate from `V 0` is optimal as soon as `2 γ^(k+1) ‖V 0 - V*‖∞ < Δ`, a finite
number of iterations.

## Main statements

* `policyValue_eq_optimalValue_of_actionGap`: the exact optimality of greedy policies within
  half the action gap, and the number of value iterations after which the greedy policy is
  optimal.

## Implementation notes

A policy `π` is greedy for `V` when its Bellman operator agrees with the optimality operator at
`V` (`policyBellman M γ π V = bellman M γ V`), as for `main`'s `greedy`
(`policyBellman_greedy`). The action values of `V` and `V*` differ by at most `γ ‖V - V*‖∞`
(`abs_qValue_sub_le`), and so do their maxima (`abs_bellman_sub_le`), so a greedy action loses
less than `Δ` against `V*`; by the gap it loses nothing. The value-iteration rate is `main`'s
approximate value iteration bound with zero one-step error,
`dist_optimalValue_approximateValueIteration_le`. Compared with `main`'s bound on the loss of a
greedy policy, `dist_optimalValue_policyValue_le_of_greedy`, the gap turns an approximate
guarantee into an exact one.

## References

* A. M. Farahmand, *Action-Gap Phenomenon in Reinforcement Learning*, NeurIPS 2011 (not read;
  unverified), as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- Within half the action gap, a greedy policy for `V` takes optimal actions, so it is optimal.
private theorem policyValue_eq_of_actionGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Δ : ℝ}
    (hgap : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a = optimalValue M γ hM hγ0 hγ1 s ∨
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤ optimalValue M γ hM hγ0 hγ1 s - Δ)
    {V : S → ℝ} (hV : 2 * γ * dist V (optimalValue M γ hM hγ0 hγ1) < Δ) (π : S → A)
    (hπ : policyBellman M γ π V = bellman M γ V) :
    policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set d := dist V Vs
  have hd : ∀ s, |V s - Vs s| ≤ d := fun s => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V Vs s
  -- The greedy action of `V` in each state is optimal for `V*`.
  have hopt : policyBellman M γ π Vs = Vs := by
    funext s
    have hq := abs_qValue_sub_le hM hγ0 hd s (π s)
    have hb := abs_bellman_sub_le hM hγ0 hd s
    have hπs : qValue M γ V s (π s) = bellman M γ V s := congrFun hπ s
    rw [bellman_optimalValue hM hγ0 hγ1] at hb
    rw [abs_le] at hq hb
    have hlow : Vs s - Δ < qValue M γ Vs s (π s) := by linarith [hq.1, hb.1]
    rcases hgap s (π s) with h | h
    · exact h
    · exact absurd h (not_le.2 hlow)
  exact (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π hopt).symm

/-- **Greedy policies are exactly optimal within half the action gap.** Let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions, real rewards
$r(s,a)$ and transition probabilities $P(s,a,s')$ that are nonnegative and sum to $1$ over $s'$,
let $0 \le \gamma < 1$, let $V^*$ be the optimal value of $M$, and let
$q^*(s,a) = r(s,a) + \gamma \sum_{s'} P(s,a,s') V^*(s')$ be its action values. Let $\Delta$ be an
action gap: for every state $s$ and action $a$, either $q^*(s,a) = V^*(s)$ or
$q^*(s,a) \le V^*(s) - \Delta$. Write $\lVert V - V^* \rVert_\infty = \max_s |V(s) - V^*(s)|$.

1. If $V : S \to \mathbb{R}$ satisfies $2\gamma \lVert V - V^* \rVert_\infty < \Delta$ (so that
   $\Delta > 0$), then every deterministic stationary policy $\pi$ greedy for $V$ (in each state
   $s$, $\pi(s)$ maximizes $r(s,a) + \gamma \sum_{s'} P(s,a,s') V(s')$ over $a$) is optimal: its
   value is $V^\pi = V^*$.
2. For every $V_0 : S \to \mathbb{R}$ and every $k$ with
   $2\gamma^{k+1} \lVert V_0 - V^* \rVert_\infty < \Delta$, the greedy policy for the $k$-th
   iterate of value iteration from $V_0$ is optimal.

Source: derived here. Background: A. M. Farahmand, *Action-Gap Phenomenon in Reinforcement
Learning*, NeurIPS 2011 (not read; unverified). -/
theorem policyValue_eq_optimalValue_of_actionGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Δ : ℝ}
    (hgap : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a = optimalValue M γ hM hγ0 hγ1 s ∨
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤ optimalValue M γ hM hγ0 hγ1 s - Δ) :
    (∀ (V : S → ℝ) (π : S → A), 2 * γ * dist V (optimalValue M γ hM hγ0 hγ1) < Δ →
      policyBellman M γ π V = bellman M γ V →
        policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1) ∧
    (∀ (V₀ : S → ℝ) (k : ℕ), 2 * γ ^ (k + 1) * dist V₀ (optimalValue M γ hM hγ0 hγ1) < Δ →
      policyValue M γ hM hγ0 hγ1 (greedy M γ (valueIteration M γ k V₀)) =
        optimalValue M γ hM hγ0 hγ1) := by
  refine ⟨fun V π hV hπ => policyValue_eq_of_actionGap hM hγ0 hγ1 hgap hV π hπ,
    fun V₀ k hk => policyValue_eq_of_actionGap hM hγ0 hγ1 hgap ?_ _ (policyBellman_greedy _)⟩
  -- Value iteration approaches `V*` at rate `γ^k`: main's bound with zero one-step error.
  have h := dist_optimalValue_approximateValueIteration_le hM hγ0 hγ1
    (V := fun n => valueIteration M γ n V₀) (ε := 0) (fun n => by
      simp only [valueIteration, Function.iterate_succ_apply', dist_self, le_refl]) k
  simp only [zero_div, mul_zero, add_zero] at h
  have h0 : valueIteration M γ 0 V₀ = V₀ := rfl
  rw [h0] at h
  calc 2 * γ * dist (valueIteration M γ k V₀) (optimalValue M γ hM hγ0 hγ1)
      ≤ 2 * γ * (γ ^ k * dist V₀ (optimalValue M γ hM hγ0 hγ1)) := by
        rw [dist_comm (valueIteration M γ k V₀), dist_comm V₀]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * γ ^ (k + 1) * dist V₀ (optimalValue M γ hM hγ0 hγ1) := by ring
    _ < Δ := hk

end Cslib.Algorithms.Lean.MarkovDecision
