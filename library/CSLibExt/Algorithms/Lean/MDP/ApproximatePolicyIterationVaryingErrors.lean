/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximate policy iteration with time-varying, one-sided evaluation errors

Approximate policy iteration evaluates the current policy `μₖ` by an estimate `Jₖ` and takes for
`μₖ₊₁` a policy greedy with respect to `Jₖ` (`policyBellman M γ μₖ₊₁ Jₖ = bellman M γ Jₖ`). The
error bound `optimalValue_sub_policyValue_approxPI_le` of `ApproximatePolicyIteration.lean` assumes
one bound `δ` on `|Jₖ - V^{μₖ}|` for every `k`. Here the errors may change with `k` and may be
bounded differently from above and from below: `-δ⁻ₖ ≤ Jₖ - V^{μₖ} ≤ δ⁺ₖ`.

## Main statements

* `approxPI_le_of_varying_errors`: in every state,
  `V*(s) - V^{μₖ}(s) ≤ γ ^ k ‖V* - V^{μ₀}‖∞ + γ / (1 - γ) ∑_{j < k} γ ^ (k - 1 - j) (δ⁺ⱼ + δ⁻ⱼ)`.
* `tendsto_dist_approxPI_of_varying_errors`: if `δ⁺ₖ + δ⁻ₖ → 0`, then
  `‖V* - V^{μₖ}‖∞ → 0`.

## Implementation notes

With `δ⁺ₖ = δ⁻ₖ = δ` for every `k`, the first statement gives
`γ ^ k ‖V* - V^{μ₀}‖∞ + 2 γ δ (1 - γ ^ k) / (1 - γ) ^ 2`, which implies main's bound. The one-step
loss `approxPI_step_le_of_varying_errors` reduces to main's
`policyValue_sub_policyValue_succ_le` by shifting `J` by the constant `(δ⁺ - δ⁻) / 2`, which does
not change which policies are greedy for it. The distance `eₖ = ‖V* - V^{μₖ}‖∞` then satisfies
`eₖ₊₁ ≤ γ eₖ + γ (δ⁺ₖ + δ⁻ₖ) / (1 - γ)`, which is unrolled for the bound and passed to the limit
for the convergence.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- A policy's Bellman operator moves by `γ c` when its argument moves by the constant `c`.
private theorem policyBellman_sub_const (hM : M.Stochastic) (π : S → A) (V : S → ℝ) (c : ℝ)
    (s : S) : policyBellman M γ π (fun s' => V s' - c) s = policyBellman M γ π V s - γ * c := by
  have h : ∑ s', M.prob s (π s) s' * (V s' - c) = ∑ s', M.prob s (π s) s' * V s' - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 s (π s), one_mul]
  simp only [policyBellman, qValue, h]
  ring

-- The Bellman optimality operator moves by `γ c` when its argument moves by the constant `c`.
private theorem bellman_sub_const (hM : M.Stochastic) (V : S → ℝ) (c : ℝ) (s : S) :
    bellman M γ (fun s' => V s' - c) s = bellman M γ V s - γ * c := by
  have hq : ∀ a, qValue M γ (fun s' => V s' - c) s a = qValue M γ V s a - γ * c := fun a =>
    policyBellman_sub_const hM (fun _ => a) V c s
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [hq]
    have := Finset.le_sup' (qValue M γ V s) (Finset.mem_univ a)
    unfold bellman
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have := Finset.le_sup' (qValue M γ (fun s' => V s' - c) s) (Finset.mem_univ a)
    rw [hq] at this
    unfold bellman
    linarith

-- A nonnegative sequence with `x (k + 1) ≤ γ x k + c k`, `0 ≤ γ < 1` and `c k → 0` tends to `0`.
private theorem tendsto_zero_of_le_mul_add {x c : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx : ∀ k, 0 ≤ x k) (h : ∀ k, x (k + 1) ≤ γ * x k + c k) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc ((1 - γ) * ε / 2) (by positivity)
  have hcN : ∀ k, N ≤ k → c k ≤ (1 - γ) * ε / 2 := fun k hk => by
    have := hN k hk
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hiter : ∀ n, x (N + n) ≤ γ ^ n * x N + ε / 2 := by
    intro n
    induction n with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ n ih =>
        have h1 := h (N + n)
        have h2 := hcN (N + n) (Nat.le_add_right N n)
        have h3 : γ * x (N + n) ≤ γ * (γ ^ n * x N + ε / 2) := mul_le_mul_of_nonneg_left ih hγ0
        have h4 : γ * (γ ^ n * x N + ε / 2) + (1 - γ) * ε / 2 = γ ^ (n + 1) * x N + ε / 2 := by
          ring
        rw [← add_assoc]
        linarith
  have ht : Tendsto (fun n => γ ^ n * x N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (x N)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (by positivity)
  refine ⟨N + N₂, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = N + n := ⟨k - N, by omega⟩
  have h1 := hiter n
  have h2 := hN₂ n (by omega)
  rw [Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx _)]
  linarith [le_abs_self (γ ^ n * x N)]

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- Shifting an estimate with `-δm ≤ J - V^μ ≤ δp` by `(δp - δm) / 2` gives an estimate within
-- `(δp + δm) / 2` of `V^μ`, for which the policies greedy for `J` are still greedy.
private theorem shift_spec {μ μ' : S → A} {J : S → ℝ} {δp δm : ℝ}
    (hp : ∀ s, J s - policyValue M γ hM hγ0 hγ1 μ s ≤ δp)
    (hm : ∀ s, policyValue M γ hM hγ0 hγ1 μ s - J s ≤ δm)
    (hμ' : policyBellman M γ μ' J = bellman M γ J) :
    (∀ s, |(fun s' => J s' - (δp - δm) / 2) s - policyValue M γ hM hγ0 hγ1 μ s| ≤
      (δp + δm) / 2) ∧
    policyBellman M γ μ' (fun s' => J s' - (δp - δm) / 2) =
      bellman M γ (fun s' => J s' - (δp - δm) / 2) := by
  refine ⟨fun s => abs_le.2 ⟨by linarith [hm s], by linarith [hp s]⟩, funext fun s => ?_⟩
  rw [policyBellman_sub_const hM, bellman_sub_const hM, congrFun hμ' s]

-- One step of approximate policy iteration with `-δm ≤ J - V^μ ≤ δp` loses at most
-- `γ (δp + δm) / (1 - γ)` in every state.
theorem approxPI_step_le_of_varying_errors {μ μ' : S → A} {J : S → ℝ} {δp δm : ℝ}
    (hp : ∀ s, J s - policyValue M γ hM hγ0 hγ1 μ s ≤ δp)
    (hm : ∀ s, policyValue M γ hM hγ0 hγ1 μ s - J s ≤ δm)
    (hμ' : policyBellman M γ μ' J = bellman M γ J) (s : S) :
    policyValue M γ hM hγ0 hγ1 μ s - policyValue M γ hM hγ0 hγ1 μ' s ≤
      γ * (δp + δm) / (1 - γ) := by
  obtain ⟨hJ, hμ''⟩ := shift_spec hM hγ0 hγ1 hp hm hμ'
  have := policyValue_sub_policyValue_succ_le hM hγ0 hγ1 hJ hμ'' s
  have e : 2 * γ * ((δp + δm) / 2) / (1 - γ) = γ * (δp + δm) / (1 - γ) := by ring
  rwa [e] at this

-- One step of the distance to the optimal value:
-- `‖V* - V^{μ'}‖∞ ≤ γ ‖V* - V^μ‖∞ + γ (δp + δm) / (1 - γ)`.
private theorem dist_optimalValue_policyValue_succ_le [Nonempty S] {μ μ' : S → A} {J : S → ℝ}
    {δp δm : ℝ} (hp : ∀ s, J s - policyValue M γ hM hγ0 hγ1 μ s ≤ δp)
    (hm : ∀ s, policyValue M γ hM hγ0 hγ1 μ s - J s ≤ δm)
    (hμ' : policyBellman M γ μ' J = bellman M γ J) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 μ') ≤
      γ * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 μ) +
        γ * (δp + δm) / (1 - γ) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set V := policyValue M γ hM hγ0 hγ1 μ
  set V' := policyValue M γ hM hγ0 hγ1 μ'
  have h1γ : 0 < 1 - γ := by linarith
  have hw : 0 ≤ δp + δm := by
    have := hp (Classical.arbitrary S)
    have := hm (Classical.arbitrary S)
    linarith
  obtain ⟨hJ, hμ''⟩ := shift_spec hM hγ0 hγ1 hp hm hμ'
  have habs : ∀ s, |Vs s - V s| ≤ dist Vs V := fun s => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist Vs V s
  refine (dist_pi_le_iff (add_nonneg (mul_nonneg hγ0 dist_nonneg)
    (div_nonneg (mul_nonneg hγ0 hw) h1γ.le))).2 fun s => ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 μ' s))]
  have h1 := (abs_le.1 (abs_bellman_sub_le hM hγ0 habs s)).2
  have h2 := abs_le.1 (abs_bellman_sub_le hM hγ0 hJ s)
  have h3 := abs_le.1 (abs_policyBellman_sub_le hM hγ0 μ' hJ s)
  have h4 := congrFun hμ'' s
  have hloss := approxPI_step_le_of_varying_errors hM hγ0 hγ1 hp hm hμ'
  have h5 := policyBellman_sub_le hM hγ0 μ' hloss s
  have h6 : bellman M γ Vs s = Vs s := congrFun (bellman_optimalValue hM hγ0 hγ1) s
  have h7 : policyBellman M γ μ' V' s = V' s :=
    congrFun (policyBellman_policyValue hM hγ0 hγ1 μ') s
  have e1 : γ * ((δp + δm) / 2) * 2 = γ * (δp + δm) := by ring
  have e2 : γ * (δp + δm) + γ * (γ * (δp + δm) / (1 - γ)) = γ * (δp + δm) / (1 - γ) := by
    field_simp; ring
  linarith [h2.1, h3.2]

/-- **Approximate policy iteration with time-varying, one-sided evaluation errors.** Let $M$ be a
Markov decision process with finitely many states, a nonempty finite set of actions, real rewards
and stochastic transition probabilities, and let $0 \le \gamma < 1$. Let $\mu_0, \mu_1, \dots$ be
deterministic policies, with values $V^{\mu_k}$, and let $J_0, J_1, \dots$ be real functions on
the states with $-\delta^-_k \le J_k(s) - V^{\mu_k}(s) \le \delta^+_k$ for every $k$ and every
state $s$, where $\delta^+_k$ and $\delta^-_k$ are real numbers. Suppose that each $\mu_{k+1}$ is
greedy for $J_k$: its Bellman operator applied to $J_k$ equals the Bellman optimality operator
applied to $J_k$. Then for every $k$ and every state $s$, with $V^*$ the optimal value and
$\lVert f \rVert_\infty$ the largest of the numbers $|f(s)|$ over the states,
$$V^*(s) - V^{\mu_k}(s) \le \gamma^k \lVert V^* - V^{\mu_0} \rVert_\infty +
\frac{\gamma}{1 - \gamma} \sum_{j < k} \gamma^{k - 1 - j} \left(\delta^+_j + \delta^-_j\right).$$

Source: derived here. -/
theorem approxPI_le_of_varying_errors {μ : ℕ → S → A} {J : ℕ → S → ℝ}
    {δp δm : ℕ → ℝ} (hp : ∀ k s, J k s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤ δp k)
    (hm : ∀ k s, policyValue M γ hM hγ0 hγ1 (μ k) s - J k s ≤ δm k)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k)) (k : ℕ) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ 0)) +
        γ / (1 - γ) * ∑ j ∈ range k, γ ^ (k - 1 - j) * (δp j + δm j) := by
  have : Nonempty S := ⟨s⟩
  set Vs := optimalValue M γ hM hγ0 hγ1
  set ε : ℕ → ℝ := fun k => dist Vs (policyValue M γ hM hγ0 hγ1 (μ k))
  have h1γ : 0 < 1 - γ := by linarith
  have hstep : ∀ k, ε (k + 1) ≤ γ * ε k + γ * (δp k + δm k) / (1 - γ) := fun k =>
    dist_optimalValue_policyValue_succ_le hM hγ0 hγ1 (hp k) (hm k) (hμ k)
  have hunroll : ∀ k, ε k ≤ γ ^ k * ε 0 +
      γ / (1 - γ) * ∑ j ∈ range k, γ ^ (k - 1 - j) * (δp j + δm j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsum : ∑ j ∈ range (k + 1), γ ^ (k + 1 - 1 - j) * (δp j + δm j) =
            γ * ∑ j ∈ range k, γ ^ (k - 1 - j) * (δp j + δm j) + (δp k + δm k) := by
          rw [sum_range_succ, mul_sum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
          congr 1
          refine sum_congr rfl fun j hj => ?_
          rw [show k - j = (k - 1 - j) + 1 by have := mem_range.1 hj; omega, pow_succ]
          ring
        calc ε (k + 1) ≤ γ * ε k + γ * (δp k + δm k) / (1 - γ) := hstep k
          _ ≤ γ * (γ ^ k * ε 0 +
                γ / (1 - γ) * ∑ j ∈ range k, γ ^ (k - 1 - j) * (δp j + δm j)) +
                γ * (δp k + δm k) / (1 - γ) := by gcongr
          _ = γ ^ (k + 1) * ε 0 +
                γ / (1 - γ) * ∑ j ∈ range (k + 1), γ ^ (k + 1 - 1 - j) * (δp j + δm j) := by
              rw [hsum]; field_simp; ring
  have habs : |Vs s - policyValue M γ hM hγ0 hγ1 (μ k) s| ≤ ε k := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist Vs _ s
  exact (le_abs_self _).trans (habs.trans (hunroll k))

/-- **Approximate policy iteration converges when the evaluation errors vanish.** Let $M$ be a
Markov decision process with finitely many states, a nonempty finite set of actions, real rewards
and stochastic transition probabilities, and let $0 \le \gamma < 1$. Let $\mu_0, \mu_1, \dots$ be
deterministic policies, with values $V^{\mu_k}$, and let $J_0, J_1, \dots$ be real functions on
the states with $-\delta^-_k \le J_k(s) - V^{\mu_k}(s) \le \delta^+_k$ for every $k$ and every
state $s$, where $\delta^+_k$ and $\delta^-_k$ are real numbers. Suppose that each $\mu_{k+1}$ is
greedy for $J_k$: its Bellman operator applied to $J_k$ equals the Bellman optimality operator
applied to $J_k$. If $\delta^+_k + \delta^-_k \to 0$ as $k \to \infty$, then
$\lVert V^* - V^{\mu_k} \rVert_\infty \to 0$, where $V^*$ is the optimal value and
$\lVert f \rVert_\infty$ is the largest of the numbers $|f(s)|$ over the states.

Source: derived here. -/
theorem tendsto_dist_approxPI_of_varying_errors {μ : ℕ → S → A} {J : ℕ → S → ℝ}
    {δp δm : ℕ → ℝ} (hp : ∀ k s, J k s - policyValue M γ hM hγ0 hγ1 (μ k) s ≤ δp k)
    (hm : ∀ k s, policyValue M γ hM hγ0 hγ1 (μ k) s - J k s ≤ δm k)
    (hμ : ∀ k, policyBellman M γ (μ (k + 1)) (J k) = bellman M γ (J k))
    (hδ : Tendsto (fun k => δp k + δm k) atTop (𝓝 0)) :
    Tendsto (fun k => dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)))
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have h0 : ∀ k, dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (μ k)) = 0 :=
      fun k => dist_eq_zero.2 (Subsingleton.elim _ _)
    simp only [h0]
    exact tendsto_const_nhds
  · refine tendsto_zero_of_le_mul_add hγ0 hγ1 (fun k => dist_nonneg)
      (fun k => dist_optimalValue_policyValue_succ_le hM hγ0 hγ1 (hp k) (hm k) (hμ k)) ?_
    simpa using (hδ.const_mul γ).div_const (1 - γ)

end Cslib.Algorithms.Lean.MarkovDecision
