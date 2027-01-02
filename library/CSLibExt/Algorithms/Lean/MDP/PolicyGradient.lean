/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The policy gradient theorem for stationary stochastic policies -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Asymptotics Filter Topology StochasticPolicy

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : MDP S A ℝ} {γ : ℝ}

/-- The discounted policy value averaged against the initial state weights `μ`. -/
noncomputable def policyObjective (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) (π : StochasticPolicy S A) : ℝ :=
  ∑ s₀, μ s₀ * stochValue M γ hM hγ0 hγ1 π s₀

/-- **Derivative of a product with a factor that vanishes at the point.** Let $E$ be a real normed
space, $x \in E$, $g : E \to \mathbb{R}$ continuous at $x$, and $r : E \to \mathbb{R}$ with Fréchet
derivative $r'$ at $x$ and $r(x) = 0$. Then $y \mapsto g(y)\, r(y)$ has the Fréchet derivative
$g(x)\, r'$ at $x$; $g$ need not be differentiable.

Source: derived here. -/
theorem hasFDerivAt_mul_of_eq_zero {g r : E → ℝ} {r' : E →L[ℝ] ℝ} {x : E}
    (hg : ContinuousAt g x) (hr : HasFDerivAt r r' x) (hr0 : r x = 0) :
    HasFDerivAt (fun y => g y * r y) (g x • r') x := by
  have hg0 : (fun y => g y - g x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by
      simpa only [sub_self] using hg.tendsto.sub (tendsto_const_nhds (x := g x)))
  have hrO : r =O[𝓝 x] (fun y => ‖y - x‖) := by
    simpa only [hr0, sub_zero] using hr.isBigO_sub.norm_right
  have he : (fun y => (g y - g x) * r y) =o[𝓝 x] (fun y => y - x) :=
    (by simpa only [one_mul] using hg0.mul_isBigO hrO :
      (fun y => (g y - g x) * r y) =o[𝓝 x] (fun y => ‖y - x‖)).of_norm_right
  rw [hasFDerivAt_iff_isLittleO]
  refine (he.add (hr.const_mul (g x)).isLittleO).congr_left fun y => ?_
  simp only [hr0, mul_zero]
  ring

omit [Fintype S] [DecidableEq S] in
private theorem sum_policyProb_fderiv_eq_zero {π : E → StochasticPolicy S A} {x : E}
    {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x) (s : S) :
    ∑ a, D s a = 0 := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hD s a
  simp only [StochasticPolicy.sum_prob] at h
  rw [← h.fderiv]
  exact (hasFDerivAt_const (c := (1 : ℝ)) x).fderiv

/-- **Policy gradient theorem (probability derivative form).** For a finite discounted MDP,
if the coordinates of the stationary policy `π` have Fréchet derivatives `D` at `x`, the
objective's derivative is `(1 - γ)⁻¹` times the discounted occupancy-weighted sum of
`Q^π(s,a) • D(s,a)`. No positivity of the action probabilities is required. Initial weights
may be arbitrary; for a probability vector they give the normalized discounted occupancy.
The hypotheses concern a single point; a policy class on an open set can be extended outside
it without affecting the local derivatives.

Source: Sutton, McAllester, Singh and Mansour, *Policy Gradient Methods for Reinforcement
Learning with Function Approximation*, NeurIPS 1999, Theorem 1 (discounted start-state form). -/
theorem hasFDerivAt_policyObjective (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) {π : E → StochasticPolicy S A} {x : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x) :
    HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
        ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • D s a) x := by
  let g (s : S) (t : E) := ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π t) s₀ s
  let r (s : S) (t : E) := ∑ a, (π t).prob s a * advantage hM hγ0 hγ1 (π x) s a
  let r' (s : S) : E →L[ℝ] ℝ := ∑ a, advantage hM hγ0 hγ1 (π x) s a • D s a
  have hg (s : S) : ContinuousAt (g s) x := by
    unfold ContinuousAt g
    exact tendsto_finsetSum _ fun s₀ _ => (tendsto_occupancy_of_tendsto hM hγ0 hγ1
      (fun s a => (hD s a).continuousAt.tendsto) s₀ s).const_mul (μ s₀)
  have hr (s : S) : HasFDerivAt (r s) (r' s) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (hD s a).mul_const (advantage hM hγ0 hγ1 (π x) s a)
  have hr' (s : S) : r' s = ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • D s a := by
    ext v
    have hzero := congrArg (fun L : E →L[ℝ] ℝ => L v) (sum_policyProb_fderiv_eq_zero hD s)
    simp only [sum_apply, zero_apply] at hzero
    simp only [r', sum_apply, smul_apply, smul_eq_mul,
      advantage, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
    hasFDerivAt_mul_of_eq_zero (hg s) (hr s)
      (sum_prob_mul_advantage hM hγ0 hγ1 (π x) s)).const_mul ((1 - γ)⁻¹)
  rw [← hasFDerivAt_sub_const_iff (policyObjective hM hγ0 hγ1 μ (π x))]
  simp only [hr'] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    performance_difference_initial hM hγ0 hγ1 (π x) (π t) μ)

/-- **Policy gradient theorem (log-score form).** At a parameter with positive action
probabilities, rewrite the probability derivatives as the probabilities times the derivatives
of their logarithms. The result is the occupancy- and policy-weighted average of the log-score
weighted by the action value, scaled by `(1 - γ)⁻¹`. -/
theorem hasFDerivAt_policyObjective_log (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) {π : E → StochasticPolicy S A} {x : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x)
    (hpos : ∀ s a, 0 < (π x).prob s a) :
    HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
        ∑ a, ((π x).prob s a * stochQValue hM hγ0 hγ1 (π x) s a) •
          fderiv ℝ (fun t => Real.log ((π t).prob s a)) x) x := by
  have h (s : S) (a : A) := ((hD s a).log (hpos s a).ne').fderiv
  have hs (s : S) (a : A) : (π x).prob s a •
      fderiv ℝ (fun t => Real.log ((π t).prob s a)) x = D s a := by
    rw [h, smul_smul, mul_inv_cancel₀ (hpos s a).ne', one_smul]
  simp only [mul_comm ((π x).prob _ _), ← smul_smul, hs]
  exact hasFDerivAt_policyObjective hM hγ0 hγ1 μ hD

/-- **Policy gradient theorem.** Let $S$ and $A$ be finite sets of states and actions, let an MDP
on them have real rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, each
$P(\cdot \mid s, a)$ a probability vector, let $0 \le \gamma < 1$ and let $\mu$ be a real weight on
the states. For a stationary stochastic policy $\pi$, with action probabilities
$\pi(a \mid s)$, let $V^\pi$ be its discounted value, the solution of
$V^\pi(s) = \sum_a \pi(a \mid s) \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi(s')\bigr)$,
let $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi(s')$ be its action value, let
$V^\pi(\mu) = \sum_{s_0} \mu(s_0) V^\pi(s_0)$, and let
$d^\pi_\mu(s) = \sum_{s_0} \mu(s_0)\, d^\pi_{s_0}(s)$, where
$d^\pi_{s_0}(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr^\pi(s_t = s \mid s_0)$ is the normalized
discounted occupancy of $s$ by the chain that $\pi$ runs from $s_0$. Let $\theta \mapsto \pi_\theta$
be a family of such policies indexed by a real normed space, and let $\theta_0$ be a parameter at
which every map $\theta \mapsto \pi_\theta(a \mid s)$ is differentiable. Then
$\theta \mapsto V^{\pi_\theta}(\mu)$ is differentiable at $\theta_0$, with

$$\nabla_\theta V^{\pi_\theta}(\mu) = \frac{1}{1 - \gamma} \sum_s d^{\pi_\theta}_\mu(s) \sum_a
Q^{\pi_\theta}(s, a)\, \nabla_\theta \pi_\theta(a \mid s)$$

at $\theta = \theta_0$, the right side taken at $\theta_0$. If moreover
$\pi_{\theta_0}(a \mid s) > 0$ for every $s$ and $a$, the same derivative is also

$$\frac{1}{1 - \gamma} \sum_s d^{\pi_\theta}_\mu(s) \sum_a \pi_\theta(a \mid s)\,
Q^{\pi_\theta}(s, a)\, \nabla_\theta \log \pi_\theta(a \mid s)$$

at $\theta = \theta_0$. Here a derivative is a Fréchet derivative, a continuous linear map on the
parameter space; on $\mathbb{R}^n$ its coordinates are the partial derivatives. The hypotheses
concern the single parameter $\theta_0$: differentiability on an open set gives them at each of its
points, and positivity is needed at $\theta_0$ only. The weight $\mu$ is any real vector.

Sources:
- [R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for
  reinforcement learning with function approximation* (Theorem 1)][sutton1999policy] (not read;
  unverified).
- [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms* (Section 9.1)][agarwal-rltheorybook] (not read; unverified). -/
theorem hasFDerivAt_policyObjective_and_log (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) {π : E → StochasticPolicy S A} {x : E}
    (hπ : ∀ s a, DifferentiableAt ℝ (fun t => (π t).prob s a) x) :
    HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
        ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
          ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • fderiv ℝ (fun t => (π t).prob s a) x) x ∧
      ((∀ s a, 0 < (π x).prob s a) →
        HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
          ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
            ∑ a, ((π x).prob s a * stochQValue hM hγ0 hγ1 (π x) s a) •
              fderiv ℝ (fun t => Real.log ((π t).prob s a)) x) x) :=
  ⟨hasFDerivAt_policyObjective hM hγ0 hγ1 μ fun s a => (hπ s a).hasFDerivAt,
    hasFDerivAt_policyObjective_log hM hγ0 hγ1 μ fun s a => (hπ s a).hasFDerivAt⟩

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
