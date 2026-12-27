/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gradients of softmax bandit objectives

A bandit with a finite set of arms $A$ and mean rewards $q : A \to \mathbb{R}$ is played by the
softmax policy $\pi_H = \mathrm{softmax}(H)$ of preferences $H : A \to \mathbb{R}$. For a
temperature $\tau$, the entropy-regularized value is
$J_\tau(H) = \sum_a \pi_H(a)\, q(a) - \tau \sum_a \pi_H(a) \log \pi_H(a)$. This file proves:

* the gradient formula $\partial J_\tau / \partial H(a) = \pi_H(a)\bigl(q(a) - \tau \log \pi_H(a)
  - J_\tau(H)\bigr)$, for every real $\tau$;
* for $\tau > 0$, the gradient vanishes exactly when $\pi_H = \mathrm{softmax}(q/\tau)$, that is,
  when $H - q/\tau$ is constant, and every such stationary point maximizes the regularized value
  over all policies, with value $\tau \log \sum_a e^{q(a)/\tau}$;
* for the gradient-bandit update $\Delta H(a') = \alpha (R - b)(\mathbf{1}\{A = a'\} -
  \pi_H(a'))$ after playing an arm $A \sim \pi_H$ and observing a reward $R$ of mean $q(A)$, the
  expected update is $\alpha$ times the gradient of $J_0$ for every baseline $b$, and the update
  preserves $\sum_a H(a)$.

## Implementation notes

The softmax is MathlibExt's, and global optimality is MathlibExt's finite Gibbs variational
principle for the entropy-regularized cost. The computation writes
$\log \pi_H(a) = H(a) - \log \sum_b e^{H(b)}$, so that
$J_\tau(H) = \sum_a \pi_H(a)(q(a) - \tau H(a)) + \tau \log \sum_b e^{H(b)}$, whose derivative
follows from the gradient of log-sum-exp.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*
  (not read; unverified), as background for the gradient-bandit algorithm.
-/

@[expose] public section

namespace Cslib.MachineLearning.SoftmaxBandit

open Real Finset MeasureTheory

variable {ι : Type*} [Fintype ι]

-- The entropy-regularized value `∑ a, p a * q a - τ ∑ a, p a * log (p a)` of a weighting `p`.
@[nolint docBlame]
noncomputable def regularizedValue (τ : ℝ) (q p : ι → ℝ) : ℝ :=
  ∑ a, p a * q a - τ * ∑ a, p a * log (p a)

-- The entropy-regularized value of the softmax policy of the preferences `H`.
@[nolint docBlame]
noncomputable def objective (τ : ℝ) (q H : ι → ℝ) : ℝ :=
  regularizedValue τ q (softmax H)

-- The gradient `π_H(a) (q(a) - τ log π_H(a) - J_τ(H))` of the objective.
@[nolint docBlame]
noncomputable def gradient (τ : ℝ) (q H : ι → ℝ) (a : ι) : ℝ :=
  softmax H a * (q a - τ * log (softmax H a) - objective τ q H)

variable [Nonempty ι]

private theorem softmax_eq_exp (H : ι → ℝ) (a : ι) : softmax H a = exp (H a - logSumExp H) := by
  rw [← log_softmax, exp_log (softmax_pos H a)]

-- The objective as `∑ a, π_H(a) (q(a) - τ H(a)) + τ log ∑ b, exp (H b)`.
private theorem objective_eq (τ : ℝ) (q H : ι → ℝ) :
    objective τ q H = ∑ a, softmax H a * (q a - τ * H a) + τ * logSumExp H := by
  have hs := sum_softmax H
  simp only [objective, regularizedValue, log_softmax]
  have h1 : ∑ a, softmax H a * (H a - logSumExp H) =
      ∑ a, softmax H a * H a - logSumExp H := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  have h2 : ∑ a, softmax H a * (q a - τ * H a) =
      ∑ a, softmax H a * q a - τ * ∑ a, softmax H a * H a := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  ring

private theorem hasFDerivAt_softmax (H : ι → ℝ) (a : ι) :
    HasFDerivAt (fun H : ι → ℝ => softmax H a)
      (softmax H a • (ContinuousLinearMap.proj a - dotL (softmax H))) H := by
  have h1 : HasFDerivAt (fun H : ι → ℝ => H a - logSumExp H)
      (ContinuousLinearMap.proj a - dotL (softmax H)) H :=
    (hasFDerivAt_apply a H).sub (hasFDerivAt_logSumExp H)
  have h2 := h1.exp
  rw [← softmax_eq_exp] at h2
  convert h2 using 1
  funext H'
  exact softmax_eq_exp H' a

/-- **Gradient of the entropy-regularized softmax bandit objective.** Let $A$ be a finite nonempty
set of arms, $q : A \to \mathbb{R}$ their mean rewards and $\tau$ a real number. For preferences
$H : A \to \mathbb{R}$, let $\pi_H(a) = e^{H(a)} / \sum_{b} e^{H(b)}$ be the softmax policy and

$$J_\tau(H) = \sum_{a} \pi_H(a)\, q(a) - \tau \sum_{a} \pi_H(a) \log \pi_H(a),$$

with $\log$ the natural logarithm. Then $J_\tau$ is differentiable at every $H$, with partial
derivatives

$$\frac{\partial J_\tau}{\partial H(a)}
  = \pi_H(a)\bigl(q(a) - \tau \log \pi_H(a) - J_\tau(H)\bigr).$$

That is, its derivative at $H$ is the linear map
$v \mapsto \sum_a v(a)\, \pi_H(a)\bigl(q(a) - \tau \log \pi_H(a) - J_\tau(H)\bigr)$.

Source: derived here. -/
theorem hasFDerivAt_objective (τ : ℝ) (q H : ι → ℝ) :
    HasFDerivAt (objective τ q) (dotL (gradient τ q H)) H := by
  have hfun : objective τ q = fun H : ι → ℝ =>
      ∑ a, softmax H a * (q a - τ * H a) + τ * logSumExp H := funext (objective_eq τ q)
  have hterm : ∀ a, HasFDerivAt (fun H : ι → ℝ => softmax H a * (q a - τ * H a))
      (softmax H a • (-(τ • ContinuousLinearMap.proj a)) +
        (q a - τ * H a) • (softmax H a • (ContinuousLinearMap.proj a - dotL (softmax H)))) H := by
    intro a
    have hlin : HasFDerivAt (fun H : ι → ℝ => q a - τ * H a)
        (-(τ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)) H := by
      have := ((τ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).hasFDerivAt
        (x := H)).const_sub (q a)
      convert this using 1
      funext H'
      simp
    exact (hasFDerivAt_softmax H a).mul hlin
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).add
    ((hasFDerivAt_logSumExp H).const_mul τ)
  rw [hfun]
  convert hsum using 1
  ext v
  have hJ := objective_eq τ q H
  have hg : ∀ a, gradient τ q H a =
      softmax H a * (q a - τ * H a - ∑ b, softmax H b * (q b - τ * H b)) := fun a => by
    rw [gradient, log_softmax, hJ]
    ring
  simp only [add_apply, sum_apply, smul_apply, neg_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotL_apply, dotProduct, hg]
  generalize hS : ∑ b, softmax H b * (q b - τ * H b) = S
  generalize hP : ∑ i, v i * softmax H i = P
  have hL : ∑ x, v x * (softmax H x * (q x - τ * H x - S)) =
      ∑ x, v x * softmax H x * (q x - τ * H x) - P * S := by
    rw [← hP, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hR : ∑ x, (softmax H x * -(τ * v x) + (q x - τ * H x) * (softmax H x * (v x - P))) =
      ∑ x, v x * softmax H x * (q x - τ * H x) - τ * P - S * P := by
    rw [← hP, ← hS, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hP]
    ring
  rw [hL, hR]
  ring

/-- **Stationary points of the entropy-regularized softmax bandit objective.** Let $A$ be a finite
nonempty set of arms, $q : A \to \mathbb{R}$ their mean rewards and $\tau > 0$. For preferences
$H : A \to \mathbb{R}$, let $\pi_H(a) = e^{H(a)} / \sum_{b} e^{H(b)}$ be the softmax policy and
$J_\tau(H) = \sum_{a} \pi_H(a)\, q(a) - \tau \sum_{a} \pi_H(a) \log \pi_H(a)$, with $\log$ the
natural logarithm, whose partial derivatives are
$g(a) = \pi_H(a)\bigl(q(a) - \tau \log \pi_H(a) - J_\tau(H)\bigr)$. Then:

1. $g(a) = 0$ for every arm $a$ if and only if $\pi_H = \mathrm{softmax}(q/\tau)$, the policy
   $a \mapsto e^{q(a)/\tau} / \sum_b e^{q(b)/\tau}$;
2. $\pi_H = \mathrm{softmax}(q/\tau)$ if and only if $H(a) - q(a)/\tau$ is the same for every
   arm $a$;
3. if $g = 0$, then $J_\tau(H) = \tau \log \sum_{a} e^{q(a)/\tau}$, and $H$ maximizes the
   regularized value over all policies: every $p : A \to [0, \infty)$ with $\sum_a p(a) = 1$
   has $\sum_{a} p(a)\, q(a) - \tau \sum_{a} p(a) \log p(a) \le J_\tau(H)$, with
   $0 \log 0 = 0$; in particular $J_\tau(H') \le J_\tau(H)$ for all preferences $H'$.

Source: derived here. -/
theorem gradient_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (q H : ι → ℝ) :
    ((∀ a, gradient τ q H a = 0) ↔ softmax H = softmax fun a => q a / τ) ∧
    ((softmax H = softmax fun a => q a / τ) ↔ ∃ c, ∀ a, H a - q a / τ = c) ∧
    ((∀ a, gradient τ q H a = 0) →
      objective τ q H = τ * logSumExp (fun a => q a / τ) ∧
      (∀ p : ι → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → regularizedValue τ q p ≤ objective τ q H) ∧
      ∀ H' : ι → ℝ, objective τ q H' ≤ objective τ q H) := by
  have hτ0 := hτ.ne'
  -- the constant shift characterization
  have hshift : (softmax H = softmax fun a => q a / τ) ↔ ∃ c, ∀ a, H a - q a / τ = c := by
    constructor
    · intro h
      refine ⟨logSumExp H - logSumExp (fun a => q a / τ), fun a => ?_⟩
      have h1 := log_softmax H a
      rw [h, log_softmax] at h1
      linarith
    · rintro ⟨c, hc⟩
      funext a
      have : H = fun a => q a / τ + c := funext fun a => by linarith [hc a]
      rw [this, softmax_add_const]
  -- the value at the softmax of `q / τ`
  have hval : objective τ q H = τ * logSumExp (fun a => q a / τ) ∨
      softmax H ≠ softmax fun a => q a / τ := by
    by_cases h : softmax H = softmax fun a => q a / τ
    · left
      simp only [objective, regularizedValue, h, log_softmax]
      have hs := sum_softmax fun a => q a / τ
      have : ∀ a, softmax (fun a => q a / τ) a * (q a / τ - logSumExp fun a => q a / τ) =
          softmax (fun a => q a / τ) a * q a / τ -
            softmax (fun a => q a / τ) a * logSumExp (fun a => q a / τ) := fun a => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hs, one_mul]
      field_simp
      ring
    · exact Or.inr h
  have hstat : (∀ a, gradient τ q H a = 0) ↔ softmax H = softmax fun a => q a / τ := by
    constructor
    · intro h
      refine hshift.2 ⟨logSumExp H - objective τ q H / τ, fun a => ?_⟩
      have h1 := h a
      rw [gradient, mul_eq_zero, or_iff_right (softmax_pos H a).ne', log_softmax] at h1
      field_simp
      linarith
    · intro h a
      rcases hval with hv | hv
      · rw [gradient, hv, h, log_softmax]
        field_simp
        ring
      · exact absurd h hv
  refine ⟨hstat, hshift, fun h => ?_⟩
  have hsm := hstat.1 h
  have hv : objective τ q H = τ * logSumExp (fun a => q a / τ) := hval.resolve_right (not_not.2 hsm)
  -- main's Gibbs variational principle, with cost `-q`
  have hmax : ∀ p : ι → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      regularizedValue τ q p ≤ objective τ q H := by
    intro p hp hsum
    have hg := (softmax_minimizes_entropyRegularizedCost hτ (fun a => -q a) p hp hsum).1
    have hneg : (fun i => -(fun a => -q a) i / τ) = fun a => q a / τ := funext fun a => by ring
    rw [hneg] at hg
    have hcost : ∀ p' : ι → ℝ, entropyRegularizedCost τ (fun a => -q a) p' =
        -regularizedValue τ q p' := fun p' => by
      simp only [entropyRegularizedCost, regularizedValue, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hcost, hcost, neg_le_neg_iff] at hg
    rw [objective, hsm]
    exact hg
  exact ⟨hv, hmax, fun H' => hmax _ (fun a => (softmax_pos H' a).le) (sum_softmax H')⟩

variable [DecidableEq ι]

/-- **The gradient-bandit update is an unbiased gradient step.** Let $A$ be a finite nonempty set
of arms. Playing arm $a$ gives a random reward with law $\nu_a$, a probability measure on
$\mathbb{R}$ with finite mean $q(a) = \int r \, d\nu_a(r)$. For preferences $H : A \to \mathbb{R}$,
let $\pi_H(a) = e^{H(a)} / \sum_{b} e^{H(b)}$ be the softmax policy and
$J_0(H) = \sum_a \pi_H(a)\, q(a)$ its expected reward. For a step size $\alpha$ and a baseline
$b$, both real, the gradient-bandit update after playing arm $A$ and observing reward $R$ is
$\Delta H(a') = \alpha (R - b)\bigl(\mathbf{1}\{A = a'\} - \pi_H(a')\bigr)$ for each arm $a'$,
and its expectation when $A \sim \pi_H$ and $R \sim \nu_A$ is

$$E(a') = \sum_{a} \pi_H(a) \int \alpha (r - b)\bigl(\mathbf{1}\{a = a'\} - \pi_H(a')\bigr)
  \, d\nu_a(r).$$

Then:

1. $J_0$ is differentiable at $H$ with partial derivatives
   $\partial J_0 / \partial H(a') = \pi_H(a')\bigl(q(a') - J_0(H)\bigr)$;
2. for every baseline $b$ and every arm $a'$,
   $E(a') = \alpha\, \pi_H(a')\bigl(q(a') - J_0(H)\bigr)$, which is $\alpha$ times the
   partial derivative of $J_0$;
3. for every arm $A$ and reward $R$, $\sum_{a'} \Delta H(a') = 0$, so the update preserves
   $\sum_a H(a)$.

Source: derived here. -/
theorem gradientBandit_update (q H : ι → ℝ) (α b : ℝ) (ν : ι → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (hint : ∀ a, Integrable id (ν a))
    (hmean : ∀ a, ∫ r, r ∂ν a = q a) :
    HasFDerivAt (objective 0 q) (dotL (gradient 0 q H)) H ∧
    (∀ a', gradient 0 q H a' = softmax H a' * (q a' - ∑ a, softmax H a * q a)) ∧
    (∀ a', ∑ a, softmax H a *
        ∫ r, α * (r - b) * ((if a = a' then 1 else 0) - softmax H a') ∂ν a =
      α * gradient 0 q H a') ∧
    ∀ (a : ι) (r : ℝ), ∑ a', α * (r - b) * ((if a = a' then 1 else 0) - softmax H a') = 0 := by
  have hg0 : ∀ a', gradient 0 q H a' = softmax H a' * (q a' - ∑ a, softmax H a * q a) := by
    intro a'
    simp [gradient, objective, regularizedValue]
  refine ⟨hasFDerivAt_objective 0 q H, hg0, fun a' => ?_, fun a r => ?_⟩
  · have hint' : ∀ a, ∫ r, α * (r - b) * ((if a = a' then 1 else 0) - softmax H a') ∂ν a =
        α * (q a - b) * ((if a = a' then 1 else 0) - softmax H a') := by
      intro a
      rw [integral_mul_const, integral_const_mul,
        integral_sub (f := fun r => r) (hint a) (integrable_const b), hmean a, integral_const]
      simp
    simp only [hint', hg0]
    have hs := sum_softmax H
    have hterm : ∀ a, softmax H a * (α * (q a - b) * ((if a = a' then 1 else 0) - softmax H a')) =
        (if a = a' then softmax H a' * (α * (q a' - b)) else 0) -
          softmax H a' * α * (softmax H a * q a) + softmax H a' * α * b * softmax H a := by
      intro a
      split_ifs with h
      · subst h
        ring
      · ring
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hs]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · have hs := sum_softmax H
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, mul_zero]

end Cslib.MachineLearning.SoftmaxBandit
