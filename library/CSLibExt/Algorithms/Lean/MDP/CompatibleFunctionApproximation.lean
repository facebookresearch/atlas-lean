/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradient
import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Compatible function approximation and the natural policy gradient

For a finite stochastic MDP with discount `0 ≤ γ < 1`, initial weights `μ`, and a family of
stationary policies `π_t` indexed by a normed space, the *compatible features* at a parameter `x`
are the derivatives `ψ(s, a) = D log π_t(a | s) |_{t = x}` of the log-probabilities, linear
functionals on the parameter space. Write `d(s) = ∑ s₀, μ s₀ d^{π_x}_{s₀}(s)` for the weighted
discounted occupancy and `F(w, v) = ∑ s, d(s) ∑ a, π_x(a | s) (ψ(s, a) w) (ψ(s, a) v)` for the
Fisher form.

* `hasFDerivAt_policyObjective_of_compatible`: if `w` solves the normal equations of the
  least-squares fit of `Q^{π_x}` by the compatible functions `(s, a) ↦ ψ(s, a) w`, weighted by
  `d(s) π_x(a | s)`, then the derivative of `t ↦ V^{π_t}(μ)` at `x` is `(1 - γ)⁻¹ F(w, ·)`: the
  action values may be replaced by their compatible fit.
* `softmax_compatible`: for the softmax policies `π_θ` of
  `CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient`, the compatible feature is
  `ψ(s, a) v = v(s, a) - ∑ b, π_θ(b | s) v(s, b)`, the advantage `A^{π_θ}` solves the normal
  equations, and the softmax policy gradient `g` satisfies
  `∑ s, ∑ a, g(s, a) v(s, a) = (1 - γ)⁻¹ F(A^{π_θ}, v)` for every direction `v`.

## Implementation notes

The first theorem subtracts the normal equations from the log-score form of the policy gradient
theorem, `hasFDerivAt_policyObjective_log`. For softmax policies, `log π_θ(a | s)` is
`θ(s, a) - lse θ s` (`StochasticPolicy.log_softmax_prob`), whose derivative comes from that of
log-sum-exp (`Real.hasFDerivAt_logSumExp`); then `ψ(s, a) A^{π_θ} = A^{π_θ}(s, a)`, as the
advantages average to zero under the policy (`sum_prob_mul_advantage`), so the residual
`Q^{π_θ}(s, a) - ψ(s, a) A^{π_θ}` is the state value, which the scores average to zero.

## References

* R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for
  reinforcement learning with function approximation*, NIPS 1999 (not read; unverified), as
  background.
* S. Kakade, *A Natural Policy Gradient*, NeurIPS 2001 (not read; unverified), as background.
* A. Agarwal, S. M. Kakade, J. D. Lee, G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, JMLR 22(98), 2021, arXiv:1908.00261,
  Lemma 5.1 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : MDP S A ℝ} {γ : ℝ}

/-- **Compatible function approximation.** Let $M$ be a Markov decision process with finitely
many states and actions, real rewards and transition probabilities that are nonnegative and sum
to $1$, let $0 \le \gamma < 1$ and let $\mu$ be real weights on the states. Let $\pi_t$, for $t$ in
a real normed space $E$, be stationary stochastic policies, and let $x \in E$ be a point at which
every probability $\pi_t(a \mid s)$ has a derivative in $t$ and every $\pi_x(a \mid s)$ is
positive. Let $\psi(s, a)$ be the derivative at $x$ of $t \mapsto \log \pi_t(a \mid s)$, a
continuous linear functional on $E$, let $Q$ be the action-value function of $\pi_x$, and let
$d(s) = \sum_{s_0} \mu(s_0)\, d_{s_0}(s)$, where $d_{s_0}$ is the normalized discounted state
occupancy of $\pi_x$ from $s_0$. If $w \in E$ solves the normal equations

$$\sum_s d(s) \sum_a \pi_x(a \mid s) \bigl(Q(s, a) - \psi(s, a) w\bigr)\, \psi(s, a) = 0$$

of the weighted least-squares fit of $Q$ by the functions $(s, a) \mapsto \psi(s, a) w$, then the
function $t \mapsto \sum_{s_0} \mu(s_0) V^{\pi_t}(s_0)$ has at $x$ the derivative

$$v \mapsto \frac{1}{1 - \gamma} \sum_s d(s) \sum_a \pi_x(a \mid s)\,
  \bigl(\psi(s, a) w\bigr) \bigl(\psi(s, a) v\bigr).$$

Source: derived here. Background: R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy
gradient methods for reinforcement learning with function approximation*, NIPS 1999 (not read;
unverified); S. Kakade, *A Natural Policy Gradient*, NeurIPS 2001 (not read; unverified). -/
theorem hasFDerivAt_policyObjective_of_compatible (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : S → ℝ) {π : E → StochasticPolicy S A} {x : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x)
    (hpos : ∀ s a, 0 < (π x).prob s a) {w : E}
    (hw : ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
      ∑ a, ((π x).prob s a * (stochQValue hM hγ0 hγ1 (π x) s a -
        fderiv ℝ (fun t => Real.log ((π t).prob s a)) x w)) •
        fderiv ℝ (fun t => Real.log ((π t).prob s a)) x = 0) :
    HasFDerivAt (fun t => policyObjective hM hγ0 hγ1 μ (π t))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) •
        ∑ a, ((π x).prob s a * fderiv ℝ (fun t => Real.log ((π t).prob s a)) x w) •
          fderiv ℝ (fun t => Real.log ((π t).prob s a)) x) x := by
  refine (hasFDerivAt_policyObjective_log hM hγ0 hγ1 μ hD hpos).congr_fderiv ?_
  refine congrArg ((1 - γ)⁻¹ • ·) ?_
  rw [← sub_eq_zero, ← hw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sub, sub_smul]

variable [Nonempty A]

omit [Fintype S] [DecidableEq S] in
-- The log-probability of a softmax policy has, at `θ`, the derivative
-- `v ↦ v(s, a) - ∑ b, π_θ(b | s) v(s, b)`, from that of log-sum-exp.
private theorem hasFDerivAt_log_softmax_prob [Finite S] (θ : S → A → ℝ) (s : S) (a : A) :
    HasFDerivAt (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => A → ℝ) s) -
        (Real.dotL (Real.softmax (θ s))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => A → ℝ) s)) θ := by
  have hfun : (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) =
      fun θ' => θ' s a - Real.logSumExp (θ' s) := by
    funext θ'
    rw [log_softmax_prob]
    rfl
  rw [hfun]
  have := Fintype.ofFinite S
  have h1 : HasFDerivAt (fun θ' : S → A → ℝ => θ' s)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => A → ℝ) s) θ :=
    hasFDerivAt_apply s θ
  have h2 := (hasFDerivAt_apply (𝕜 := ℝ) a (θ s)).comp θ h1
  have h3 := (Real.hasFDerivAt_logSumExp (θ s)).comp θ h1
  exact h2.sub h3

/-- **Compatible function approximation for softmax policies.** Let $M$ be a Markov decision
process with finitely many states and a nonempty finite set of actions, real rewards and
transition probabilities that are nonnegative and sum to $1$, let $0 \le \gamma < 1$ and let $\mu$
be real weights on the states. For logits $\theta(s, a)$ let $\pi_\theta$ be the softmax policy,
$\pi_\theta(a \mid s) = e^{\theta(s, a)} / \sum_b e^{\theta(s, b)}$, with action-value function
$Q$, state-value function $V$ and advantage $A(s, a) = Q(s, a) - V(s)$. Let
$d(s) = \sum_{s_0} \mu(s_0)\, d_{s_0}(s)$, where $d_{s_0}$ is the normalized discounted state
occupancy of $\pi_\theta$ from $s_0$, and let
$g(s, a) = \frac{1}{1 - \gamma}\, d(s)\, \pi_\theta(a \mid s)\, A(s, a)$ be the softmax policy
gradient. Let $\psi(s, a)$ be the derivative at $\theta$ of $\theta' \mapsto
\log \pi_{\theta'}(a \mid s)$, a linear functional on the logits. Then:

1. every map $\theta' \mapsto \log \pi_{\theta'}(a \mid s)$ is differentiable at $\theta$;
2. $\psi(s, a) v = v(s, a) - \sum_b \pi_\theta(b \mid s)\, v(s, b)$ for every direction $v$;
3. $A$ solves the normal equations
   $\sum_s d(s) \sum_a \pi_\theta(a \mid s) \bigl(Q(s, a) - \psi(s, a) A\bigr) \psi(s, a) = 0$;
4. for every direction $v$,

$$\sum_{s, a} g(s, a)\, v(s, a) = \frac{1}{1 - \gamma} \sum_s d(s) \sum_a
  \pi_\theta(a \mid s)\, \bigl(\psi(s, a) A\bigr) \bigl(\psi(s, a) v\bigr).$$

Source: derived here. Background: A. Agarwal, S. M. Kakade, J. D. Lee, G. Mahajan, *On the Theory
of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, JMLR 22(98), 2021,
arXiv:1908.00261, Lemma 5.1 (not read; unverified); S. Kakade, *A Natural Policy Gradient*,
NeurIPS 2001 (not read; unverified). -/
theorem softmax_compatible (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → ℝ)
    (θ : S → A → ℝ) :
    (∀ s a, DifferentiableAt ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ) ∧
    (∀ s a (v : S → A → ℝ),
      fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ v =
        v s a - ∑ b, (softmax θ).prob s b * v s b) ∧
    (∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s) •
      ∑ a, ((softmax θ).prob s a * (stochQValue hM hγ0 hγ1 (softmax θ) s a -
        fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ
          (advantage hM hγ0 hγ1 (softmax θ)))) •
        fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ = 0) ∧
    (∀ v : S → A → ℝ, ∑ s, ∑ a, softmaxPolicyGradient hM hγ0 hγ1 μ θ s a * v s a =
      (1 - γ)⁻¹ * ∑ s, (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s) *
        ∑ a, (softmax θ).prob s a *
          fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ
            (advantage hM hγ0 hγ1 (softmax θ)) *
          fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ v) := by
  set ψ : S → A → (S → A → ℝ) →L[ℝ] ℝ :=
    fun s a => fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ with hψdef
  have hval : ∀ s a (v : S → A → ℝ), ψ s a v = v s a - ∑ b, (softmax θ).prob s b * v s b := by
    intro s a v
    change fderiv ℝ (fun θ' : S → A → ℝ => Real.log ((softmax θ').prob s a)) θ v = _
    rw [(hasFDerivAt_log_softmax_prob θ s a).fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Real.dotL_apply, dotProduct, Real.softmax, softmax_prob, mul_comm]
  -- the advantages average to zero under the policy
  have h0 : ∀ s, ∑ b, (softmax θ).prob s b * advantage hM hγ0 hγ1 (softmax θ) s b = 0 :=
    sum_prob_mul_advantage hM hγ0 hγ1 (softmax θ)
  have hψA : ∀ s a, ψ s a (advantage hM hγ0 hγ1 (softmax θ)) =
      advantage hM hγ0 hγ1 (softmax θ) s a := by
    intro s a
    rw [hval, h0, sub_zero]
  -- the scores average to zero under the policy
  have hscore : ∀ s (v : S → A → ℝ), ∑ a, (softmax θ).prob s a * ψ s a v = 0 := by
    intro s v
    simp only [hval, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (softmax θ).sum_prob,
      one_mul, sub_self]
  refine ⟨fun s a => (hasFDerivAt_log_softmax_prob θ s a).differentiableAt, hval, ?_, ?_⟩
  · ext v
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    -- the residual `Q(s, a) - ψ(s, a) A` is the state value
    have hterm : ∀ a, (softmax θ).prob s a * (stochQValue hM hγ0 hγ1 (softmax θ) s a -
        ψ s a (advantage hM hγ0 hγ1 (softmax θ))) * ψ s a v =
        stochValue M γ hM hγ0 hγ1 (softmax θ) s * ((softmax θ).prob s a * ψ s a v) := by
      intro a
      rw [hψA, advantage]
      ring
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, hscore, mul_zero, mul_zero]
  · intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : ∑ a, (softmax θ).prob s a * ψ s a (advantage hM hγ0 hγ1 (softmax θ)) * ψ s a v =
        ∑ a, (softmax θ).prob s a * advantage hM hγ0 hγ1 (softmax θ) s a * v s a := by
      simp only [hψA, hval, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul,
        sub_zero]
    rw [hc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [softmaxPolicyGradient]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
