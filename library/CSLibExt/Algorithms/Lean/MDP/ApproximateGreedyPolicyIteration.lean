/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration

/-!
# Approximate policy iteration with approximate greedy steps

Approximate policy iteration evaluates the current policy `μₖ` only approximately, by an estimate
`Jₖ` with sup-norm error at most `δ`. In `ApproximatePolicyIteration.lean` the next policy is
exactly greedy for `Jₖ` (`T_{μₖ₊₁} Jₖ = T Jₖ`). Here the greedy step is also approximate: the next
policy is greedy for `Jₖ` within `ε`, that is `T_{μₖ₊₁} Jₖ ≥ T Jₖ - ε` in every state. Then

* `approxGreedyPI_step_le`: one step loses at most `(ε + 2 γ δ) / (1 - γ)` in every state;
* `approxGreedyPI_le`: in every state,
  `0 ≤ V*(s) - V^{μₖ}(s) ≤ γ ^ k ‖V* - V^{μ₀}‖∞ + (ε + 2 γ δ) / (1 - γ) ^ 2`.

With `ε = 0` the hypotheses are those of `main`'s `optimalValue_sub_policyValue_approxPI_le`, and
the upper bound is its conclusion; that theorem is not restated or used here.

## Implementation notes

The proofs follow those of `policyValue_sub_policyValue_succ_le` and
`optimalValue_sub_policyValue_approxPI_le`, with `ε` carried through the key inequality
`T V^μ ≤ T_{μ'} V^μ + ε + 2 γ δ`, and reuse `policyBellman_sub_le`. The sign `ε ≥ 0` need not be
assumed: it follows from `T_{μ'} J ≤ T J` (`policyBellman_le_bellman`).

## References

* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, J. Control Theory
  Appl. 9(3) (2011), 310–335, Section 3, Eq. (42) (not read; unverified), for the case `ε = 0`.
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996 (not
  read; unverified), as background.
* R. Munos, *Error Bounds for Approximate Policy Iteration*, ICML 2003 (not read; unverified), as
  background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

-- The key inequality: if `|J - V^μ| ≤ δ` and `μ'` is greedy for `J` within `ε`, then
-- `T V^μ ≤ T_{μ'} V^μ + ε + 2 γ δ` pointwise.
private theorem bellman_le_policyBellman_add_of_approxGreedy {μ μ' : S → A} {J : S → ℝ}
    {δ ε : ℝ} (hJ : ∀ s, |J s - policyValue M γ hM hγ0 hγ1 μ s| ≤ δ)
    (hμ' : ∀ s, bellman M γ J s - ε ≤ policyBellman M γ μ' J s) (s : S) :
    bellman M γ (policyValue M γ hM hγ0 hγ1 μ) s ≤
      policyBellman M γ μ' (policyValue M γ hM hγ0 hγ1 μ) s + (ε + 2 * γ * δ) := by
  have h1 := abs_le.1 (abs_bellman_sub_le hM hγ0 hJ s)
  have h2 := abs_le.1 (abs_policyBellman_sub_le hM hγ0 μ' hJ s)
  have h3 := hμ' s
  linarith [h1.1, h2.2]

-- One step with a `δ`-accurate evaluation and an `ε`-greedy improvement loses at most
-- `(ε + 2 γ δ) / (1 - γ)` in every state.
theorem approxGreedyPI_step_le {μ μ' : S → A} {J : S → ℝ} {δ ε : ℝ}
    (hJ : ∀ s, |J s - policyValue M γ hM hγ0 hγ1 μ s| ≤ δ)
    (hμ' : ∀ s, bellman M γ J s - ε ≤ policyBellman M γ μ' J s) (s : S) :
    policyValue M γ hM hγ0 hγ1 μ s - policyValue M γ hM hγ0 hγ1 μ' s ≤
      (ε + 2 * γ * δ) / (1 - γ) := by
  have : Nonempty S := ⟨s⟩
  set V := policyValue M γ hM hγ0 hγ1 μ
  set V' := policyValue M γ hM hγ0 hγ1 μ'
  have h1γ : 0 < 1 - γ := by linarith
  set D : S → ℝ := fun s => V s - V' s
  set m := Finset.univ.sup' Finset.univ_nonempty D
  have hD : ∀ s, D s ≤ m := fun s => Finset.le_sup' D (Finset.mem_univ s)
  have hpt : ∀ s, D s ≤ (ε + 2 * γ * δ) + γ * m := by
    intro s
    have h1 := bellman_le_policyBellman_add_of_approxGreedy hM hγ0 hγ1 hJ hμ' s
    have h2 := policyBellman_sub_le hM hγ0 μ' hD s
    have h3 : policyBellman M γ μ V s ≤ bellman M γ V s := policyBellman_le_bellman μ V s
    have h4 : policyBellman M γ μ V s = V s := congrFun (policyBellman_policyValue hM hγ0 hγ1 μ) s
    have h5 : policyBellman M γ μ' V' s = V' s :=
      congrFun (policyBellman_policyValue hM hγ0 hγ1 μ') s
    simp only [D] at h2 ⊢
    linarith
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty D
  have hm : m ≤ (ε + 2 * γ * δ) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]
    have := hpt s₀
    rw [← hs₀] at this
    linarith
  exact (hD s).trans hm

/-- **Approximate policy iteration with approximate greedy steps.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards $r(s,a)$ and
transition probabilities $P(s,a,s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s,a) + \gamma \sum_{s'} P(s,a,s') V(s')\bigr)$, with optimal value $V^*$,
and for a deterministic stationary policy $\mu$ let $T^\mu$ be its Bellman operator,
$(T^\mu V)(s) = r(s,\mu(s)) + \gamma \sum_{s'} P(s,\mu(s),s') V(s')$, and $V^\mu$ its value. Let
$\delta, \varepsilon \in \mathbb{R}$, let $\mu_0, \mu_1, \dots$ be deterministic stationary policies
and $J_0, J_1, \dots$ functions from states to $\mathbb{R}$ such that for every $k$ and every state
$s$

$$|J_k(s) - V^{\mu_k}(s)| \le \delta \qquad \text{and} \qquad
  (T^{\mu_{k+1}} J_k)(s) \ge (T J_k)(s) - \varepsilon:$$

each policy is evaluated within $\delta$, and the next policy is greedy for that estimate within
$\varepsilon$. Then for every $k$ and every state $s$

$$0 \le V^*(s) - V^{\mu_k}(s) \le \gamma^k \lVert V^* - V^{\mu_0} \rVert_\infty +
  \frac{\varepsilon + 2\gamma\delta}{(1 - \gamma)^2},$$

where $\lVert V^* - V^{\mu_0} \rVert_\infty = \max_s |V^*(s) - V^{\mu_0}(s)|$.

Source: derived here, except for the upper bound in the case $\varepsilon = 0$, which is
D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, J. Control Theory
Appl. 9(3) (2011), 310–335, Section 3, Eq. (42), in non-asymptotic form (not read; unverified).
Background: D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific,
1996 (not read; unverified); R. Munos, *Error Bounds for Approximate Policy Iteration*, ICML 2003
(not read; unverified). -/
theorem approxGreedyPI_le {μ : ℕ → S → A} {J : ℕ → S → ℝ} {δ ε : ℝ}
    (hJ : ∀ k s, |J k s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ δ)
    (hμ : ∀ k s, bellman M γ (J k) s - ε ≤ policyBellman M γ (μ (k + 1)) (J k) s) (k : ℕ)
    (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ∧
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
        γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
          (ε + 2 * γ * δ) / (1 - γ) ^ 2 := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set V : ℕ → S → ℝ := fun k => policyValue M γ hM hγ0 hγ1 (μ k)
  refine ⟨sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 (μ k) s), ?_⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hJ 0 s)
  -- `ε ≥ 0`, since a policy's Bellman operator never exceeds the optimality operator.
  have hε : 0 ≤ ε := by
    have h1 := hμ 0 s
    have h2 := policyBellman_le_bellman (M := M) (γ := γ) (μ (0 + 1)) (J 0) s
    linarith
  set β := (ε + 2 * γ * δ) / (1 - γ)
  have hβ : ε + 2 * γ * δ + γ * β = β := by simp only [β]; field_simp; ring
  have hβ0 : 0 ≤ β := by simp only [β]; positivity
  set e : ℕ → ℝ := fun k => dist Vs (V k)
  have habs : ∀ k s, |Vs s - V k s| ≤ e k := fun k s => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist Vs (V k) s
  -- one step: `e (k + 1) ≤ γ e k + β`
  have hstep : ∀ k, e (k + 1) ≤ γ * e k + β := by
    intro k
    have hpt : ∀ s, Vs s - V (k + 1) s ≤ γ * e k + β := by
      intro s
      have h1 := (abs_le.1 (abs_bellman_sub_le hM hγ0 (habs k) s)).2
      have h2 := bellman_le_policyBellman_add_of_approxGreedy hM hγ0 hγ1 (hJ k) (hμ k) s
      have hloss : ∀ s, V k s - V (k + 1) s ≤ β := fun s =>
        approxGreedyPI_step_le hM hγ0 hγ1 (hJ k) (hμ k) s
      have h3 := policyBellman_sub_le hM hγ0 (μ (k + 1)) hloss s
      have h4 : bellman M γ Vs s = Vs s := congrFun (bellman_optimalValue hM hγ0 hγ1) s
      have h5 : policyBellman M γ (μ (k + 1)) (V (k + 1)) s = V (k + 1) s :=
        congrFun (policyBellman_policyValue hM hγ0 hγ1 (μ (k + 1))) s
      linarith
    refine (dist_pi_le_iff (add_nonneg (mul_nonneg hγ0 dist_nonneg) hβ0)).2 fun s => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s))]
    exact hpt s
  -- unrolled: `e k ≤ γ ^ k e 0 + β / (1 - γ)`
  have hunroll : ∀ k, e k ≤ γ ^ k * e 0 + β / (1 - γ) := by
    intro k
    induction k with
    | zero =>
        have : 0 ≤ β / (1 - γ) := div_nonneg hβ0 h1γ.le
        simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
        have hβ' : γ * (β / (1 - γ)) + β = β / (1 - γ) := by field_simp; ring
        calc e (k + 1) ≤ γ * e k + β := hstep k
          _ ≤ γ * (γ ^ k * e 0 + β / (1 - γ)) + β := by gcongr
          _ = γ ^ (k + 1) * e 0 + β / (1 - γ) := by rw [pow_succ]; linarith [hβ']
  have hβ2 : β / (1 - γ) = (ε + 2 * γ * δ) / (1 - γ) ^ 2 := by simp only [β]; field_simp
  calc Vs s - V k s ≤ e k := (le_abs_self _).trans (habs k s)
    _ ≤ γ ^ k * e 0 + β / (1 - γ) := hunroll k
    _ = _ := by rw [hβ2]

end Cslib.Algorithms.Lean.MarkovDecision
