/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module
import MathlibExt.Probability.FiniteProbability

/-!
# One variance loss for on- and off-policy fine-tuning

For finite prompts and responses, let $\rho(x)\ge0$ be prompt weights, let the reference, sampling
and trained policies be positive, and let $\beta\ne0$. The loss is the weighted sum of half the
sampling variance of $r(x,y)-\beta\log(\pi(y\mid x)/\pi_{\mathrm{ref}}(y\mid x))$; it is zero
exactly when $\pi$ equals the exponential tilt $\pi^*\propto\pi_{\mathrm{ref}}e^{r/\beta}$ at every
prompt of positive weight. For $\beta>0$ this tilt is the KL-regularized reward-maximizing policy.
With sampling frozen at the current positive differentiable policy, the loss derivative is $-\beta$
times the derivative of the regularized objective.

## References

* Y. Tang, T. Cohen, D. W. Zhang, M. Valko and R. Munos, *RL-finetuning LLMs from on- and off-policy
  data with a single algorithm*, arXiv:2503.19612, 2025 (not read; unverified): one loss for data
  from any policy, whose minimizers are the KL-regularized optimal policy and whose gradient on data
  from the current policy is, up to a factor, the gradient of the regularized objective.
-/

@[expose] public section

namespace Cslib.MachineLearning.VariancePolicyLoss

open Finset Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Regularized reward of a response.** Let $X$ and $Y$ be finite sets of prompts and responses,
$r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ and $\pi$ policies, giving each
prompt $x$ a probability mass function on $Y$, and $\beta$ a real number. The regularized reward of
a response $y$ to a prompt $x$ is
$$f_\pi(x, y) = r(x, y) - \beta \log\bigl(\pi(y \mid x) / \pi_{\mathrm{ref}}(y \mid x)\bigr),$$
with the natural logarithm, $\log 0 = 0$ and $a / 0 = 0$.

Source: Y. Tang, T. Cohen, D. W. Zhang, M. Valko and R. Munos, *RL-finetuning LLMs from on- and
off-policy data with a single algorithm*, arXiv:2503.19612, 2025 (not read; unverified), for the
reward minus $\beta$ times the log-ratio of the trained policy to the reference policy; adapted:
here with the conventions $\log 0 = 0$ and $a / 0 = 0$. -/
noncomputable def regularizedReward (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    (π : X → PMF Y) (x : X) (y : Y) : ℝ :=
  r (x, y) - β * Real.log ((π x y).toReal / (πref x y).toReal)

/-- **Variance loss of a policy.** Let $X$ and $Y$ be finite sets of prompts and responses,
$\rho : X \to \mathbb{R}$ weights on the prompts, $r : X \times Y \to \mathbb{R}$ a reward,
$\pi_{\mathrm{ref}}$ a reference policy, giving each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta$ a real number. For policies $\pi$ and $\mu$
of the same kind, let
$f_\pi(x, y) = r(x, y) - \beta \log\bigl(\pi(y \mid x) / \pi_{\mathrm{ref}}(y \mid x)\bigr)$, with
the natural logarithm, $\log 0 = 0$ and $a / 0 = 0$. The variance loss of $\pi$ under the sampling
policy $\mu$ is
$$L_\mu(\pi) = \sum_{x \in X} \rho(x)\, \frac12 \sum_{y \in Y} \mu(y \mid x)
\Bigl(f_\pi(x, y) - \sum_{y' \in Y} \mu(y' \mid x)\, f_\pi(x, y')\Bigr)^2,$$
the weighted sum over the prompts of half the variance of $f_\pi(x, \cdot)$ under
$\mu(\cdot \mid x)$.

Source: Y. Tang, T. Cohen, D. W. Zhang, M. Valko and R. Munos, *RL-finetuning LLMs from on- and
off-policy data with a single algorithm*, arXiv:2503.19612, 2025 (not read; unverified), for a loss
on data drawn from any policy whose minimizers are the KL-regularized optimal policy; adapted: here
written as half the variance of the regularized reward under the sampling policy, summed over the
prompts with weights $\rho(x)$. -/
noncomputable def varianceLoss (ρ : X → ℝ) (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    (μ π : X → PMF Y) : ℝ :=
  ∑ x, ρ x * (1 / 2 * ∑ y, (μ x y).toReal * (regularizedReward r πref β π x y -
    ∑ y', (μ x y').toReal * regularizedReward r πref β π x y') ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype X] in
-- The derivative of half a variance: the covariance with the derivatives.
private theorem hasFDerivAt_halfVariance {w : Y → ℝ} (hw : ∑ y, w y = 1) {F : Y → E → ℝ}
    {F' : Y → E →L[ℝ] ℝ} {θ₀ : E} (hF : ∀ y, HasFDerivAt (F y) (F' y) θ₀) :
    HasFDerivAt (fun θ => 1 / 2 * ∑ y, w y * (F y θ - ∑ y', w y' * F y' θ) ^ 2)
      (∑ y, (w y * (F y θ₀ - ∑ y', w y' * F y' θ₀)) • F' y) θ₀ := by
  have hm : HasFDerivAt (fun θ => ∑ y', w y' * F y' θ) (∑ y', w y' • F' y') θ₀ :=
    HasFDerivAt.fun_sum fun y' _ => (hF y').const_mul (w y')
  have hterm : ∀ y ∈ (univ : Finset Y), HasFDerivAt
      (fun θ => w y * (F y θ - ∑ y', w y' * F y' θ) ^ 2)
      (w y • ((F y θ₀ - ∑ y', w y' * F y' θ₀) • (F' y - ∑ y', w y' • F' y') +
        (F y θ₀ - ∑ y', w y' * F y' θ₀) • (F' y - ∑ y', w y' • F' y'))) θ₀ := by
    intro y _
    have h := ((hF y).sub hm).fun_mul ((hF y).sub hm)
    simp only [← sq] at h
    exact h.const_mul (w y)
  refine ((HasFDerivAt.fun_sum hterm).const_mul (1 / 2)).congr_fderiv ?_
  set m := ∑ y', w y' * F y' θ₀
  have h0 : ∑ y, w y * (F y θ₀ - m) = 0 := by
    rw [Finset.sum_congr rfl fun y _ => mul_sub (w y) _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw, one_mul, sub_self]
  have e : ∀ y, w y • ((F y θ₀ - m) • (F' y - ∑ y', w y' • F' y') +
      (F y θ₀ - m) • (F' y - ∑ y', w y' • F' y')) =
      (2 : ℝ) • ((w y * (F y θ₀ - m)) • F' y - (w y * (F y θ₀ - m)) • ∑ y', w y' • F' y') :=
    fun y => by module
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.smul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_smul, h0, zero_smul, sub_zero, smul_smul]
  norm_num

omit [Fintype X] [Fintype Y] in
-- The derivative of the regularized reward of a response, and the score.
private theorem hasFDerivAt_regularizedReward (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    {π : E → X → PMF Y} {θ₀ : E} {x : X} {y : Y}
    (hd : DifferentiableAt ℝ (fun θ => (π θ x y).toReal) θ₀) (hp : 0 < π θ₀ x y)
    (hr : 0 < πref x y) :
    HasFDerivAt (fun θ => regularizedReward r πref β (π θ) x y)
      ((-β) • fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀) θ₀ ∧
    fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀ =
      ((π θ₀ x y).toReal)⁻¹ • fderiv ℝ (fun θ => (π θ x y).toReal) θ₀ := by
  have hg := hd.hasFDerivAt
  have hg0 : (π θ₀ x y).toReal ≠ 0 := (ENNReal.toReal_pos hp.ne' (PMF.apply_ne_top _ _)).ne'
  have hc0 : (πref x y).toReal ≠ 0 := (ENNReal.toReal_pos hr.ne' (PMF.apply_ne_top _ _)).ne'
  have hψ := (hg.log hg0).fderiv
  have hlog := (hg.mul_const ((πref x y).toReal)⁻¹).log (mul_ne_zero hg0 (inv_ne_zero hc0))
  refine ⟨?_, hψ⟩
  have hF := (hasFDerivAt_const (r (x, y)) θ₀).sub (hlog.const_mul β)
  simp only [regularizedReward, div_eq_mul_inv]
  refine hF.congr_fderiv ?_
  rw [hψ, zero_sub, smul_smul, smul_smul, ← neg_smul, smul_smul]
  congr 1
  field_simp

/-- **One variance loss for on- and off-policy fine-tuning.** Let $X$ and $Y$ be finite sets of
prompts and responses, $\rho : X \to \mathbb{R}$ weights on the prompts,
$r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a reference policy with
$\pi_{\mathrm{ref}}(y \mid x) > 0$ for all $x$ and $y$, and $\beta$ a real number. For policies
$\pi$ and $\mu$, giving each prompt a probability mass function on $Y$, let
$f_\pi(x, y) = r(x, y) - \beta \log(\pi(y \mid x) / \pi_{\mathrm{ref}}(y \mid x))$ and let
$L_\mu(\pi) = \sum_x \rho(x)\, \frac12 \sum_y \mu(y \mid x) (f_\pi(x, y) - m_{\mu, \pi}(x))^2$, with
$m_{\mu, \pi}(x) = \sum_y \mu(y \mid x) f_\pi(x, y)$, be the variance loss; $\log$ is the natural
logarithm.

1. Let $\beta \ne 0$ and $\rho(x) \ge 0$ for every $x$, let $\mu$ be a policy with
   $\mu(y \mid x) > 0$ and $\pi$ a policy with $\pi(y \mid x) > 0$ for all $x$ and $y$, and let
   $\pi^*(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta} / Z(x)$, with
   $Z(x) = \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{r(x, y')/\beta}$. Then $L_\mu(\pi) = 0$ if
   and only if $\pi(\cdot \mid x) = \pi^*(\cdot \mid x)$ for every prompt $x$ with $\rho(x) > 0$.
2. Let $E$ be a real normed space, $\theta \mapsto \pi_\theta$ a family of policies indexed by $E$
   and $\theta_0 \in E$, such that, for all $x$ and $y$, $\pi_{\theta_0}(y \mid x) > 0$ and
   $\theta \mapsto \pi_\theta(y \mid x)$ is differentiable at $\theta_0$, and let $\psi(x, y)$ be
   the derivative of $\theta \mapsto \log \pi_\theta(y \mid x)$ at $\theta_0$. Then for every policy
   $\mu$, $\theta \mapsto L_\mu(\pi_\theta)$ has at $\theta_0$ the derivative
   $$-\beta \sum_x \rho(x) \sum_y \mu(y \mid x)\,
   \bigl(f_{\pi_{\theta_0}}(x, y) - m_{\mu, \pi_{\theta_0}}(x)\bigr)\, \psi(x, y),$$
and, for the objective
$J(\theta) = \sum_x \rho(x) \sum_y \pi_\theta(y \mid x)\, f_{\pi_\theta}(x, y)$, there is a
continuous linear map $D$ such that $J$ has the derivative $D$ at $\theta_0$ and
$\theta \mapsto L_{\pi_{\theta_0}}(\pi_\theta)$, with the sampling policy frozen at
$\pi_{\theta_0}$, has the derivative $-\beta D$ at $\theta_0$.

Source: items 1 and 2 have known forms: Y. Tang, T. Cohen, D. W. Zhang, M. Valko and R. Munos,
*RL-finetuning LLMs from on- and off-policy data with a single algorithm*, arXiv:2503.19612, 2025
(not read; unverified), state that the minimizers of their loss do not depend on the policy that
generated the data and are the KL-regularized optimal policy $\pi^*$, which is item 1 for $\beta >
0$, and that with data from the current policy the gradient of the loss is, up to a factor, the
gradient of the regularized objective, which is the last part of item 2. Derived here: item 1 for
$\beta < 0$, the derivative of item 2 for every sampling policy and the factor $-\beta$, with their
proofs. -/
theorem varianceLoss_spec (ρ : X → ℝ) (r : X × Y → ℝ) {πref : X → PMF Y}
    (hπref : ∀ x y, 0 < πref x y) (β : ℝ) :
    (β ≠ 0 → (∀ x, 0 ≤ ρ x) → ∀ μ π : X → PMF Y, (∀ x y, 0 < μ x y) → (∀ x y, 0 < π x y) →
      (varianceLoss ρ r πref β μ π = 0 ↔ ∀ x, 0 < ρ x → π x = optimalPolicy r πref β x)) ∧
    ∀ (π : E → X → PMF Y) (θ₀ : E), (∀ x y, DifferentiableAt ℝ (fun θ => (π θ x y).toReal) θ₀) →
      (∀ x y, 0 < π θ₀ x y) →
      (∀ μ : X → PMF Y, HasFDerivAt (fun θ => varianceLoss ρ r πref β μ (π θ))
        ((-β) • ∑ x, ρ x • ∑ y, ((μ x y).toReal * (regularizedReward r πref β (π θ₀) x y -
          ∑ y', (μ x y').toReal * regularizedReward r πref β (π θ₀) x y')) •
            fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀) θ₀) ∧
      ∃ D : E →L[ℝ] ℝ, HasFDerivAt (fun θ => ∑ x, ρ x * ∑ y, (π θ x y).toReal *
          regularizedReward r πref β (π θ) x y) D θ₀ ∧
        HasFDerivAt (fun θ => varianceLoss ρ r πref β (π θ₀) (π θ)) ((-β) • D) θ₀ := by
  have hsum : ∀ p : PMF Y, ∑ y, (p y).toReal = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one
  have hpos : ∀ (p : PMF Y) y, 0 < p y → 0 < (p y).toReal := fun p y h =>
    ENNReal.toReal_pos h.ne' (p.apply_ne_top y)
  refine ⟨fun hβ hρ μ π hμ hπ => ?_, fun π θ₀ hd hp => ?_⟩
  · -- The loss vanishes exactly at the tilted policy.
    set F := regularizedReward r πref β π
    set m := fun x => ∑ y', (μ x y').toReal * F x y'
    have hT : ∀ x, 0 ≤ 1 / 2 * ∑ y, (μ x y).toReal * (F x y - m x) ^ 2 := fun x =>
      mul_nonneg (by norm_num) (sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg
        (sq_nonneg _))
    -- The regularized reward of the tilted policy does not depend on the response.
    have hstar : ∀ x y, regularizedReward r πref β (optimalPolicy r πref β) x y =
        β * Real.log (partitionFunction r πref β x) := by
      intro x y
      have hZ := partitionFunction_pos r πref β x
      have hr0 := hpos _ _ (hπref x y)
      rw [regularizedReward, optimalPolicy_toReal,
        show (πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x /
          (πref x y).toReal = Real.exp (r (x, y) / β) / partitionFunction r πref β x by
          field_simp,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, mul_sub, mul_div_cancel₀ _ hβ]
      ring
    constructor
    · intro h x hx
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (hρ x) (hT x)).1 h x (mem_univ x)
      have h1 : ∑ y, (μ x y).toReal * (F x y - m x) ^ 2 = 0 := by
        have := (mul_eq_zero.1 h0).resolve_left hx.ne'
        linarith
      have hF : ∀ y, F x y = m x := fun y => by
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg
          (sq_nonneg (F x y - m x))).1 h1 y (mem_univ y)
        have := (mul_eq_zero.1 h2).resolve_left (hpos _ _ (hμ x y)).ne'
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have hπy : ∀ y, (π x y).toReal =
          (πref x y).toReal * Real.exp (r (x, y) / β) * Real.exp (-m x / β) := fun y => by
        have hl : Real.log ((π x y).toReal / (πref x y).toReal) = (r (x, y) - m x) / β := by
          rw [eq_div_iff hβ]
          have := hF y
          simp only [F, regularizedReward] at this
          linarith
        have hr0 := hpos _ _ (hπref x y)
        have e := Real.exp_log (div_pos (hpos _ _ (hπ x y)) hr0)
        rw [hl, sub_div, sub_eq_add_neg, Real.exp_add, ← neg_div] at e
        rw [mul_assoc, e]
        field_simp
      have hZ := partitionFunction_pos r πref β x
      have hc : Real.exp (-m x / β) = (partitionFunction r πref β x)⁻¹ := by
        have h1 := hsum (π x)
        rw [Finset.sum_congr rfl fun y _ => hπy y, ← Finset.sum_mul] at h1
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
      refine PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)).1 ?_
      rw [hπy, hc, optimalPolicy_toReal]
      ring
    · intro h
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases (hρ x).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have hFx : ∀ y, F x y = β * Real.log (partitionFunction r πref β x) := fun y => by
          change regularizedReward r πref β π x y = _
          rw [regularizedReward, h x h0]
          exact hstar x y
        have hmx : m x = β * Real.log (partitionFunction r πref β x) := by
          change ∑ y', (μ x y').toReal * F x y' = _
          rw [Finset.sum_congr rfl fun y _ => congrArg (fun c => (μ x y).toReal * c) (hFx y),
            ← Finset.sum_mul, hsum, one_mul]
        change ρ x * (1 / 2 * ∑ y, (μ x y).toReal * (F x y - m x) ^ 2) = 0
        simp only [hFx, hmx, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, Finset.sum_const_zero]
  · -- The derivatives.
    have hF := fun x y => hasFDerivAt_regularizedReward r πref β (hd x y) (hp x y) (hπref x y)
    have hgen : ∀ μ : X → PMF Y, HasFDerivAt (fun θ => varianceLoss ρ r πref β μ (π θ))
        ((-β) • ∑ x, ρ x • ∑ y, ((μ x y).toReal * (regularizedReward r πref β (π θ₀) x y -
          ∑ y', (μ x y').toReal * regularizedReward r πref β (π θ₀) x y')) •
            fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀) θ₀ := by
      intro μ
      have h := HasFDerivAt.fun_sum (u := univ) fun x _ =>
        (hasFDerivAt_halfVariance (hsum (μ x)) fun y => (hF x y).1).const_mul (ρ x)
      refine h.congr_fderiv ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ => by module
    refine ⟨hgen, ?_⟩
    set Dπ := fun x y => fderiv ℝ (fun θ => (π θ x y).toReal) θ₀
    set F := regularizedReward r πref β (π θ₀)
    have hsumD : ∀ x, ∑ y, Dπ x y = 0 := fun x => by
      have h := HasFDerivAt.fun_sum (u := univ) fun y _ => (hd x y).hasFDerivAt
      simp only [hsum] at h
      exact h.unique (hasFDerivAt_const 1 θ₀)
    have hg0 : ∀ x y, (π θ₀ x y).toReal ≠ 0 := fun x y => (hpos _ _ (hp x y)).ne'
    refine ⟨∑ x, ρ x • ∑ y, F x y • Dπ x y, ?_, ?_⟩
    · have h := HasFDerivAt.fun_sum (u := univ) fun x _ => (HasFDerivAt.fun_sum (u := univ)
        fun y _ => (hd x y).hasFDerivAt.fun_mul (hF x y).1).const_mul (ρ x)
      refine h.congr_fderiv (Finset.sum_congr rfl fun x _ => ?_)
      congr 1
      rw [Finset.sum_congr rfl fun y _ => show (π θ₀ x y).toReal •
          ((-β) • fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀) +
          regularizedReward r πref β (π θ₀) x y • fderiv ℝ (fun θ => (π θ x y).toReal) θ₀ =
          (-β) • Dπ x y + F x y • Dπ x y by
        rw [(hF x y).2, smul_smul, smul_smul]
        congr 2
        have := hg0 x y
        field_simp,
        Finset.sum_add_distrib, ← Finset.smul_sum, hsumD, smul_zero, zero_add]
    · refine (hgen (π θ₀)).congr_fderiv ?_
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Finset.sum_congr rfl fun y _ => show ((π θ₀ x y).toReal * (F x y -
          ∑ y', (π θ₀ x y').toReal * F x y')) •
          fderiv ℝ (fun θ => Real.log (π θ x y).toReal) θ₀ =
          F x y • Dπ x y - (∑ y', (π θ₀ x y').toReal * F x y') • Dπ x y by
        rw [(hF x y).2, smul_smul, ← sub_smul]
        congr 1
        have := hg0 x y
        field_simp,
        Finset.sum_sub_distrib, ← Finset.smul_sum, hsumD, smul_zero, sub_zero]

end Cslib.MachineLearning.VariancePolicyLoss
