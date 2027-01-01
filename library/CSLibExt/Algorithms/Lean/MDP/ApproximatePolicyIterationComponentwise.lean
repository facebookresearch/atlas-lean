/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration

/-!
# Componentwise error propagation of approximate policy iteration

One step of approximate policy iteration evaluates the current policy `μ` approximately, by
`J = V^μ + e`, and takes a policy `μ'` greedy for `J` (`T_{μ'} J = T J`). In every state, with the
transition matrices `P_σ` of the policies and an optimal policy `π*`:

* the value lost by the step is at most `γ (I - γ P_{μ'})⁻¹ (P_{μ'} - P_μ) e`;
* the distance to the optimal value propagates as
  `V* - V^{μ'} ≤ γ P_{π*} (V* - V^μ) + γ (P_{μ'} (I - γ P_{μ'})⁻¹ (I - γ P_μ) - P_{π*}) e`.

The inverse `(I - γ P)⁻¹ c` is the value `mrpValue P c` of the Markov reward process with
transitions `P` and reward `c`. These matrix inequalities are the step from which weighted
`L_p` bounds on approximate policy iteration follow, unlike the sup-norm bounds of
`ApproximatePolicyIteration`.

## Main statement

* `approxPI_step_le_componentwise`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Simplex

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

-- The policy value equation, written with the transition probabilities.
private theorem policyValue_apply_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : S → A) (s : S) :
    policyValue M γ hM hγ0 hγ1 σ s = M.reward s (σ s) +
      γ * ∑ s', M.prob s (σ s) s' * policyValue M γ hM hγ0 hγ1 σ s' :=
  (congrFun (policyBellman_policyValue hM hγ0 hγ1 σ) s).symm

-- A policy's transition matrix applied to a vector, as a sum.
private theorem transitionMatrix_mulVec_apply (σ : S → A) (v : S → ℝ) (s : S) :
    (transitionMatrix M σ *ᵥ v) s = ∑ s', M.prob s (σ s) s' * v s' := by
  simp [transitionMatrix, mulVec, dotProduct]

variable [DecidableEq S] [Fintype A] [Nonempty A]

omit [DecidableEq S] in
-- A greedy policy for `J` does at least as well on `J` as any policy `σ`.
private theorem policyBellman_le_of_greedy {μ' : S → A} {J : S → ℝ}
    (hgreedy : policyBellman M γ μ' J = bellman M γ J) (σ : S → A) (s : S) :
    M.reward s (σ s) + γ * ∑ s', M.prob s (σ s) s' * J s' ≤
      M.reward s (μ' s) + γ * ∑ s', M.prob s (μ' s) s' * J s' := by
  have h := policyBellman_le_bellman (M := M) (γ := γ) σ J s
  rw [← hgreedy] at h
  simpa only [policyBellman, qValue] using h

/-- **Componentwise error propagation of approximate policy iteration.** Let $M$ be a Markov
decision process with finitely many states $s$, a finite nonempty set of actions, rewards
$r(s, a)$ and transition probabilities $p(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$. For a deterministic stationary policy $\sigma$, let $P_\sigma$ be its
transition matrix, $P_\sigma(s, s') = p(s, \sigma(s), s')$, and $V^\sigma$ its value; let $V^\ast$
be the optimal value, and $\pi^\ast$ a policy with $V^{\pi^\ast} = V^\ast$. For a policy $\mu$ and
an estimate $J$ of its value, write $e = J - V^\mu$ for the evaluation error, and let $\mu'$ be
greedy for $J$: in every state $s$, the action $\mu'(s)$ maximizes
$r(s, a) + \gamma \sum_{s'} p(s, a, s') J(s')$ over the actions $a$. Write $R(c)$ for the
discounted value of a reward $c$ under $P_{\mu'}$, the unique solution of
$R(c) = c + \gamma P_{\mu'} R(c)$. Since this equation has exactly one solution for every $c$, the
matrix $I - \gamma P_{\mu'}$ is invertible and $R(c) = (I - \gamma P_{\mu'})^{-1} c$. Then, in every
state:

1. $V^\mu - V^{\mu'} \le \gamma\, R\big((P_{\mu'} - P_\mu) e\big)$;
2. $V^\ast - V^{\mu'} \le \gamma P_{\pi^\ast} (V^\ast - V^\mu) + \gamma w$, where
   $w = P_{\mu'} R\big((I - \gamma P_\mu) e\big) - P_{\pi^\ast} e$.

In matrix form,
$w = \big( P_{\mu'} (I - \gamma P_{\mu'})^{-1} (I - \gamma P_\mu) - P_{\pi^\ast} \big) e$.

Source: derived here. Background: R. Munos, *Error Bounds for Approximate Policy Iteration*,
Proceedings of the 20th International Conference on Machine Learning (ICML), 2003 (not read;
unverified). -/
theorem approxPI_step_le_componentwise (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ' πstar : S → A} (μ : S → A) (J : S → ℝ) (hgreedy : policyBellman M γ μ' J = bellman M γ J)
    (hstar : policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1) :
    let V := policyValue M γ hM hγ0 hγ1 μ
    let e := J - V
    let R := mrpValue (transitionMatrix M μ') (transitionMatrix_mem_rowStochastic hM μ') hγ0 hγ1
    V - policyValue M γ hM hγ0 hγ1 μ' ≤
        γ • R ((transitionMatrix M μ' - transitionMatrix M μ) *ᵥ e) ∧
      optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 μ' ≤
        γ • (transitionMatrix M πstar *ᵥ (optimalValue M γ hM hγ0 hγ1 - V)) +
          γ • (transitionMatrix M μ' *ᵥ R (e - γ • (transitionMatrix M μ *ᵥ e)) -
            transitionMatrix M πstar *ᵥ e) := by
  intro V e R
  set V' := policyValue M γ hM hγ0 hγ1 μ'
  set Vs := optimalValue M γ hM hγ0 hγ1
  set hP' := transitionMatrix_mem_rowStochastic hM μ'
  set x := (transitionMatrix M μ' - transitionMatrix M μ) *ᵥ e
  have hx : ∀ s, x s = ∑ s', M.prob s (μ' s) s' * e s' - ∑ s', M.prob s (μ s) s' * e s' :=
    fun s => by simp only [x, sub_mulVec, Pi.sub_apply, transitionMatrix_mulVec_apply]
  -- the two value equations and the greedy step, at a state `s`
  have hV : ∀ s, V s = M.reward s (μ s) + γ * ∑ s', M.prob s (μ s) s' * V s' :=
    policyValue_apply_eq hM hγ0 hγ1 μ
  have hV' : ∀ s, V' s = M.reward s (μ' s) + γ * ∑ s', M.prob s (μ' s) s' * V' s' :=
    policyValue_apply_eq hM hγ0 hγ1 μ'
  -- `Σ p(s, μ' s, ·) V' = Σ p(s, μ' s, ·) J - Σ p(s, μ' s, ·) e - Σ p(s, μ' s, ·) (V - V')`
  have e2 : ∀ s, ∑ s', M.prob s (μ' s) s' * V' s' = ∑ s', M.prob s (μ' s) s' * J s' -
      ∑ s', M.prob s (μ' s) s' * e s' - ∑ s', M.prob s (μ' s) s' * (V s' - V' s') := fun s => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by simp only [e, Pi.sub_apply]; ring
  -- item 1
  have h1 : V - V' ≤ γ • R x := by
    rw [← mrpValue_smul]
    refine le_mrpValue hP' hγ0 hγ1 fun s => ?_
    have hg := policyBellman_le_of_greedy hgreedy μ s
    have e1 : ∑ s', M.prob s (μ s) s' * V s' =
        ∑ s', M.prob s (μ s) s' * J s' - ∑ s', M.prob s (μ s) s' * e s' := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by simp only [e, Pi.sub_apply]; ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, transitionMatrix, of_apply]
    have key : V s - V' s = (M.reward s (μ s) + γ * ∑ s', M.prob s (μ s) s' * J s') -
        (M.reward s (μ' s) + γ * ∑ s', M.prob s (μ' s) s' * J s') +
        (γ * (∑ s', M.prob s (μ' s) s' * e s' - ∑ s', M.prob s (μ s) s' * e s') +
          γ * ∑ s', M.prob s (μ' s) s' * (V s' - V' s')) := by
      rw [hV s, hV' s, e1, e2 s]; ring
    linarith
  refine ⟨h1, fun s => ?_⟩
  -- `R ((I - γ P_μ) e) = e + γ R x`
  have hR : e + γ • R x = R (e - γ • (transitionMatrix M μ *ᵥ e)) := by
    refine eq_mrpValue hP' hγ0 hγ1 fun s => ?_
    have hRx : R x s = x s + γ * ∑ s', transitionMatrix M μ' s s' * R x s' :=
      mrpValue_eq hP' hγ0 hγ1 x s
    have e3 : ∑ s', transitionMatrix M μ' s s' * (e + γ • R x) s' =
        ∑ s', M.prob s (μ' s) s' * e s' + γ * ∑ s', M.prob s (μ' s) s' * R x s' := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ => by
        simp only [transitionMatrix, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [transitionMatrix, of_apply] at hRx
    rw [e3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRx, hx s, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, transitionMatrix_mulVec_apply]
    ring
  -- item 2, at the state `s`
  have hVs : Vs s = M.reward s (πstar s) + γ * ∑ s', M.prob s (πstar s) s' * Vs s' := by
    have := policyValue_apply_eq hM hγ0 hγ1 πstar s
    rwa [hstar] at this
  have hg := policyBellman_le_of_greedy hgreedy πstar s
  have e4 : ∑ s', M.prob s (πstar s) s' * Vs s' = ∑ s', M.prob s (πstar s) s' * (Vs s' - V s') +
      ∑ s', M.prob s (πstar s) s' * J s' - ∑ s', M.prob s (πstar s) s' * e s' := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by simp only [e, Pi.sub_apply]; ring
  have hD : ∑ s', M.prob s (μ' s) s' * (V s' - V' s') ≤
      γ * ∑ s', M.prob s (μ' s) s' * R x s' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    have h := h1 s'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    have hp := hM.1 s (μ' s) s'
    calc M.prob s (μ' s) s' * (V s' - V' s') ≤ M.prob s (μ' s) s' * (γ * R x s') :=
          mul_le_mul_of_nonneg_left h hp
      _ = γ * (M.prob s (μ' s) s' * R x s') := by ring
  have e6 : (transitionMatrix M μ' *ᵥ R (e - γ • (transitionMatrix M μ *ᵥ e))) s =
      ∑ s', M.prob s (μ' s) s' * e s' + γ * ∑ s', M.prob s (μ' s) s' * R x s' := by
    rw [← hR, transitionMatrix_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e6,
    transitionMatrix_mulVec_apply]
  have key : Vs s - V' s = (M.reward s (πstar s) + γ * ∑ s', M.prob s (πstar s) s' * J s') -
      (M.reward s (μ' s) + γ * ∑ s', M.prob s (μ' s) s' * J s') +
      (γ * ∑ s', M.prob s (πstar s) s' * (Vs s' - V s') +
        γ * (∑ s', M.prob s (μ' s) s' * e s' - ∑ s', M.prob s (πstar s) s' * e s') +
        γ * ∑ s', M.prob s (μ' s) s' * (V s' - V' s')) := by
    rw [hVs, hV' s, e4, e2 s]; ring
  have hγD := mul_le_mul_of_nonneg_left hD hγ0
  linarith

end Cslib.Algorithms.Lean.MarkovDecision
