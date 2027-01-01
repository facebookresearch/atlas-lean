/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Guided sampling of one-dimensional Gaussian data

Classifier-free guidance with weight $w$ replaces the score of the data by $(1 + w)$ times the
conditional score minus $w$ times the unconditional score, as if sampling the law whose density
is proportional to $p_1^{1 + w} p_0^{-w}$. Does the deterministic probability-flow sampler,
driven by this guided score, produce that law? For one-dimensional Gaussian data, with conditional
law $\mathcal N(\mu_1, s_1^2)$ and unconditional law $\mathcal N(\mu_0, s_0^2)$, the flow is affine
and solves in closed form. Started at the noise level $T$ with a variance $v(T)$ such that
$v(T)/T^2 \to 1$, it ends with a variance that tends to $s_1^2 (s_1^2/s_0^2)^w$ as $T \to \infty$.
For $w(s_1^2 - s_0^2) < s_0^2$ the law proportional to $p_1^{1 + w} p_0^{-w}$ is Gaussian with
variance $1/((1 + w)/s_1^2 - w/s_0^2)$, and the two variances agree only for $s_1 = s_0$, $w = 0$
or $w = -1$; for $w(s_1^2 - s_0^2) \ge s_0^2$ the function $p_1^{1 + w} p_0^{-w}$ is not
integrable.

* `guidedVelocity`: the velocity of the guided probability-flow equation
  $dx/d\sigma = v(\sigma, x)$.
* `flowSlope`: the slope $A_T$ of the flow from the noise level $T$ to $0$.
* `guidedVelocity_eq_score`: the velocity is $-\sigma$ times the guided combination of the scores
  of $\mathcal N(\mu_1, s_1^2 + \sigma^2)$ and $\mathcal N(\mu_0, s_0^2 + \sigma^2)$.
* `exists_solution_and_sub_eq`: solutions exist through every value at every noise level, and two
  solutions on $[0, T]$ differ at $0$ by $A_T$ times their difference at $T$.
* `variance_flow`: the flow on $[0, T]$ multiplies variances by $A_T^2$.
* `tendsto_flowSlope_sq_mul`: a start with variance $v(T)$, $v(T)/T^2 \to 1$, gives an output
  variance tending to $s_1^2 (s_1^2/s_0^2)^w$.
* `not_integrable_tilted`: for $w(s_1^2 - s_0^2) \ge s_0^2$ the function $p_1^{1 + w} p_0^{-w}$ is
  not integrable.
* `flowVariance_cmp_tiltedVariance`: for $w(s_1^2 - s_0^2) < s_0^2$ the function
  $p_1^{1 + w} p_0^{-w}$ is a multiple of a Gaussian density with variance
  $W = 1/((1 + w)/s_1^2 - w/s_0^2)$, and the comparison of $s_1^2 (s_1^2/s_0^2)^w$ with $W$.

**Reading.** For $w(s_1^2 - s_0^2) < s_0^2$ the law with density proportional to
$p_1^{1 + w} p_0^{-w}$ is Gaussian with variance $W = 1/((1 + w)/s_1^2 - w/s_0^2)$. Started at a
large noise level with a variance close to $T^2$, the guided flow ends instead at a variance close
to $V = s_1^2 (s_1^2/s_0^2)^w$. With $s_1 \ne s_0$, guidance ($w > 0$) gives $V < W$, a narrower
output than the guided law; weights $-1 < w < 0$ give $V > W$, and $w < -1$ again $V < W$. For
example $w = 1$, $s_0 = 1$, $s_1 = 1/2$ give $V = 1/16$ and $W = 1/7$. For
$w(s_1^2 - s_0^2) \ge s_0^2$ the guided law does not exist, while the variance of the output still
tends to $V$.

## References

* J. Ho and T. Salimans, *Classifier-free diffusion guidance*, NeurIPS 2021 Workshop on Deep
  Generative Models and Downstream Applications.
* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021.
* T. Karras, M. Aittala, T. Aila and S. Laine, *Elucidating the design space of diffusion-based
  generative models*, NeurIPS 2022.
* B. Wang and J. J. Vastola, *The unreasonable effectiveness of Gaussian score approximation for
  diffusion models and its applications*, arXiv:2412.09726 (2024).
* A. Bradley and P. Nakkiran, *Classifier-free guidance is a predictor-corrector*, arXiv (2024).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)

namespace Cslib.MachineLearning.GuidedGaussianFlow

/-- **The velocity of the guided probability-flow equation for one-dimensional Gaussian data.** For
real numbers $w, \mu_0, s_0, \mu_1, s_1, \sigma, x$, the number $\sigma\bigl((1 + w)(x -
\mu_1)/(s_1^2 + \sigma^2) - w(x - \mu_0)/(s_0^2 + \sigma^2)\bigr)$. The guided probability-flow
equation is $dx/d\sigma = v(\sigma, x)$ for this velocity $v$, run from a noise level $\sigma = T$
down to $\sigma = 0$; the data law $\mathcal N(\mu_1, s_1^2)$ is the conditional one and
$\mathcal N(\mu_0, s_0^2)$ the unconditional one, and $w$ is the guidance weight.

Source: the guided combination of scores is that of J. Ho and T. Salimans, *Classifier-free
diffusion guidance*, NeurIPS 2021 Workshop on Deep Generative Models and Downstream Applications;
the probability-flow equation $dx/d\sigma = -\sigma \nabla \log p(x; \sigma)$ is that of Y. Song, J.
Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based generative modeling
through stochastic differential equations*, ICLR 2021, in the variance-exploding form of T. Karras,
M. Aittala, T. Aila and S. Laine, *Elucidating the design space of diffusion-based generative
models*, NeurIPS 2022; written here for Gaussian data. -/
noncomputable def guidedVelocity (w μ₀ s₀ μ₁ s₁ σ x : ℝ) : ℝ :=
  σ * ((1 + w) * (x - μ₁) / (s₁ ^ 2 + σ ^ 2) - w * (x - μ₀) / (s₀ ^ 2 + σ ^ 2))

/-- **The slope of the guided flow from the noise level $T$ to $0$.** For real numbers
$w, s_0, s_1, T$, the number $(s_1^2/(s_1^2 + T^2))^{(1 + w)/2} ((s_0^2 + T^2)/s_0^2)^{w/2}$, with
real powers of nonnegative numbers.

Source: introduced here as notation. -/
noncomputable def flowSlope (w s₀ s₁ T : ℝ) : ℝ :=
  (s₁ ^ 2 / (s₁ ^ 2 + T ^ 2)) ^ ((1 + w) / 2) * ((s₀ ^ 2 + T ^ 2) / s₀ ^ 2) ^ (w / 2)

variable {w μ₀ s₀ μ₁ s₁ : ℝ}

-- The integrating factor of the guided equation.
private noncomputable def phi (w s₀ s₁ σ : ℝ) : ℝ :=
  (s₁ ^ 2 + σ ^ 2) ^ ((1 + w) / 2) * (s₀ ^ 2 + σ ^ 2) ^ (-w / 2)

-- The integrating factor is positive.
private lemma phi_pos (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (σ : ℝ) : 0 < phi w s₀ s₁ σ := by
  unfold phi
  positivity

-- The linear coefficient `a` of the equation `x' = a x - b`.
private noncomputable def coefA (w s₀ s₁ σ : ℝ) : ℝ :=
  σ * ((1 + w) / (s₁ ^ 2 + σ ^ 2) - w / (s₀ ^ 2 + σ ^ 2))

-- The constant term `b` of the equation `x' = a x - b`.
private noncomputable def coefB (w μ₀ s₀ μ₁ s₁ σ : ℝ) : ℝ :=
  σ * ((1 + w) * μ₁ / (s₁ ^ 2 + σ ^ 2) - w * μ₀ / (s₀ ^ 2 + σ ^ 2))

-- The guided velocity is affine in `x`: `v = a x - b`.
private lemma guidedVelocity_eq (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (σ x : ℝ) :
    guidedVelocity w μ₀ s₀ μ₁ s₁ σ x = coefA w s₀ s₁ σ * x - coefB w μ₀ s₀ μ₁ s₁ σ := by
  have h0 : 0 < s₀ ^ 2 + σ ^ 2 := by positivity
  have h1 : 0 < s₁ ^ 2 + σ ^ 2 := by positivity
  unfold guidedVelocity coefA coefB
  field_simp
  ring

-- The derivative of the integrating factor: `phi' = a phi`.
private lemma hasDerivAt_phi (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (σ : ℝ) :
    HasDerivAt (phi w s₀ s₁) (coefA w s₀ s₁ σ * phi w s₀ s₁ σ) σ := by
  have h0 : 0 < s₀ ^ 2 + σ ^ 2 := by positivity
  have h1 : 0 < s₁ ^ 2 + σ ^ 2 := by positivity
  have d1 : HasDerivAt (fun τ => (s₁ ^ 2 + τ ^ 2) ^ ((1 + w) / 2))
      ((1 + w) / 2 * (s₁ ^ 2 + σ ^ 2) ^ ((1 + w) / 2 - 1) * (2 * σ)) σ := by
    have := ((hasDerivAt_pow 2 σ).const_add (s₁ ^ 2)).rpow_const (p := (1 + w) / 2)
      (Or.inl h1.ne')
    convert this using 1
    push_cast
    ring
  have d0 : HasDerivAt (fun τ => (s₀ ^ 2 + τ ^ 2) ^ (-w / 2))
      (-w / 2 * (s₀ ^ 2 + σ ^ 2) ^ (-w / 2 - 1) * (2 * σ)) σ := by
    have := ((hasDerivAt_pow 2 σ).const_add (s₀ ^ 2)).rpow_const (p := -w / 2)
      (Or.inl h0.ne')
    convert this using 1
    push_cast
    ring
  have := d1.mul d0
  unfold phi coefA
  convert this using 1
  rw [rpow_sub h1, rpow_sub h0, rpow_one, rpow_one]
  field_simp
  ring

-- The integrating factor is continuous.
private lemma continuous_phi (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) : Continuous (phi w s₀ s₁) := by
  unfold phi
  apply Continuous.mul
  · refine Continuous.rpow_const (by fun_prop) (fun σ => Or.inl ?_)
    positivity
  · refine Continuous.rpow_const (by fun_prop) (fun σ => Or.inl ?_)
    positivity

-- The constant term is continuous.
private lemma continuous_coefB (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Continuous (coefB w μ₀ s₀ μ₁ s₁) := by
  unfold coefB
  refine continuous_id.mul ((Continuous.div (by fun_prop) (by fun_prop) (fun σ => ?_)).sub
    (Continuous.div (by fun_prop) (by fun_prop) (fun σ => ?_)))
  · positivity
  · positivity

-- The guided equation has a solution through every value at every time.
private lemma exists_solution_aux (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (T xT : ℝ) :
    ∃ x : ℝ → ℝ, x T = xT ∧ ∀ σ, HasDerivAt x (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (x σ)) σ := by
  set h : ℝ → ℝ := fun τ => coefB w μ₀ s₀ μ₁ s₁ τ / phi w s₀ s₁ τ with hh
  have hcont : Continuous h :=
    (continuous_coefB hs₀ hs₁).div (continuous_phi hs₀ hs₁) (fun τ => (phi_pos hs₀ hs₁ τ).ne')
  set K := xT / phi w s₀ s₁ T + ∫ τ in (0 : ℝ)..T, h τ with hK
  refine ⟨fun σ => phi w s₀ s₁ σ * (K - ∫ τ in (0 : ℝ)..σ, h τ), ?_, fun σ => ?_⟩
  · simp only [hK]
    rw [add_sub_cancel_right]
    field_simp [(phi_pos hs₀ hs₁ T).ne']
  · have hI : HasDerivAt (fun σ => ∫ τ in (0 : ℝ)..σ, h τ) (h σ) σ :=
      (hcont.integral_hasStrictDerivAt 0 σ).hasDerivAt
    have := (hasDerivAt_phi (w := w) hs₀ hs₁ σ).mul ((hasDerivAt_const σ K).sub hI)
    convert this using 1
    rw [guidedVelocity_eq hs₀ hs₁]
    have hp := (phi_pos (w := w) hs₀ hs₁ σ).ne'
    simp only [Pi.sub_apply, hh]
    field_simp
    ring

-- The ratio of the integrating factor at `0` and at `T` is the flow slope.
private lemma phi_div_phi (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (T : ℝ) :
    phi w s₀ s₁ 0 / phi w s₀ s₁ T = flowSlope w s₀ s₁ T := by
  unfold phi flowSlope
  have a0 : 0 < s₀ ^ 2 := by positivity
  have a1 : 0 < s₁ ^ 2 := by positivity
  have b0 : 0 < s₀ ^ 2 + T ^ 2 := by positivity
  have b1 : 0 < s₁ ^ 2 + T ^ 2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [div_rpow a1.le b1.le, div_rpow b0.le a0.le, neg_div, rpow_neg a0.le, rpow_neg b0.le]
  have c1 := rpow_pos_of_pos a1 ((1 + w) / 2)
  have c2 := rpow_pos_of_pos b1 ((1 + w) / 2)
  have c3 := rpow_pos_of_pos a0 (w / 2)
  have c4 := rpow_pos_of_pos b0 (w / 2)
  field_simp

-- Two solutions on `[0, T]` differ at `0` by the flow slope times their difference at `T`.
private lemma sub_eq_aux (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ}
    (hx : ∀ σ ∈ Icc 0 T,
      HasDerivWithinAt x (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (x σ)) (Icc 0 T) σ)
    (hy : ∀ σ ∈ Icc 0 T,
      HasDerivWithinAt y (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (y σ)) (Icc 0 T) σ) :
    x 0 - y 0 = flowSlope w s₀ s₁ T * (x T - y T) := by
  set g : ℝ → ℝ := fun σ => (x σ - y σ) / phi w s₀ s₁ σ with hg
  have hderiv : ∀ σ ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) σ := by
    intro σ hσ
    have hd := (hx σ hσ).sub (hy σ hσ)
    have hp := (hasDerivAt_phi (w := w) hs₀ hs₁ σ).hasDerivWithinAt (s := Icc 0 T)
    have := hd.div hp (phi_pos hs₀ hs₁ σ).ne'
    convert this using 1
    rw [guidedVelocity_eq hs₀ hs₁, guidedVelocity_eq hs₀ hs₁, Pi.sub_apply]
    ring
  have hcont : ContinuousOn g (Icc 0 T) := fun σ hσ => (hderiv σ hσ).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun σ hσ => (hderiv σ (Ico_subset_Icc_self hσ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hσ)) T ⟨hT, le_rfl⟩
  have hp0 := phi_pos (w := w) hs₀ hs₁ 0
  have hpT := phi_pos (w := w) hs₀ hs₁ T
  rw [← phi_div_phi hs₀ hs₁ T]
  simp only [hg] at hconst
  field_simp at hconst ⊢
  linarith

/-- **For $s_0, s_1 > 0$ the guided velocity is $-\sigma$ times the guided combination of the two
Gaussian scores at the noise level $\sigma$.** Let $w, \mu_0, \mu_1, \sigma, x$ be real numbers and
$s_0, s_1 > 0$. For $i = 0, 1$ let $p_i(\cdot\,; \sigma)$ be the density of the Gaussian law with
mean $\mu_i$ and variance $s_i^2 + \sigma^2$, and $\nabla \log p_i(x; \sigma)$ the derivative at $x$
of its logarithm, its score. Then $v(\sigma, x) = -\sigma\bigl((1 + w)\nabla \log p_1(x; \sigma) - w
\nabla \log p_0(x; \sigma)\bigr)$ for the guided velocity $v$.

Source: the guided combination of scores is that of J. Ho and T. Salimans, *Classifier-free
diffusion guidance*, NeurIPS 2021 Workshop on Deep Generative Models and Downstream Applications;
the Gaussian score at a noise level is in B. Wang and J. J. Vastola, *The unreasonable effectiveness
of Gaussian score approximation for diffusion models and its applications*, arXiv:2412.09726 (2024),
Section 2.2. Derived here: this identity. -/
theorem guidedVelocity_eq_score (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (σ x : ℝ) :
    guidedVelocity w μ₀ s₀ μ₁ s₁ σ x =
      -σ * ((1 + w) * logDensityScore (gaussianPDFReal μ₁ (s₁ ^ 2 + σ ^ 2).toNNReal) x -
        w * logDensityScore (gaussianPDFReal μ₀ (s₀ ^ 2 + σ ^ 2).toNNReal) x) := by
  have key : ∀ μ s : ℝ, 0 < s → logDensityScore (gaussianPDFReal μ (s ^ 2 + σ ^ 2).toNNReal) x =
      (μ - x) / (s ^ 2 + σ ^ 2) := by
    intro μ s hs
    have hv : 0 < s ^ 2 + σ ^ 2 := by positivity
    have hv' : ((s ^ 2 + σ ^ 2).toNNReal : ℝ) = s ^ 2 + σ ^ 2 := Real.coe_toNNReal _ hv.le
    have hne : (s ^ 2 + σ ^ 2).toNNReal ≠ 0 := by
      intro h
      rw [h] at hv'
      simp at hv'
      linarith
    have : NeZero (s ^ 2 + σ ^ 2).toNNReal := ⟨hne⟩
    have hpos := gaussianPDFReal_pos μ (s ^ 2 + σ ^ 2).toNNReal x hne
    have hd := (hasDerivAt_gaussianPDFReal_argument μ (s ^ 2 + σ ^ 2).toNNReal x).log hpos.ne'
    rw [logDensityScore, hd.hasGradientAt.gradient, hv']
    simp only [conj_trivial]
    field_simp
  rw [key μ₁ s₁ hs₁, key μ₀ s₀ hs₀]
  unfold guidedVelocity
  ring

/-- **For $s_0, s_1 > 0$ the guided flow has a solution through every value at every noise level,
and two solutions on $[0, T]$ differ at $0$ by the flow slope times their difference at $T$.** Let
$w, \mu_0, \mu_1$ be real numbers, $s_0, s_1 > 0$ and $v$ the guided velocity. Then:

1. for all real numbers $T$ and $x_T$ there is a function $x$ with $x(T) = x_T$ that has at every
   $\sigma$ the derivative $v(\sigma, x(\sigma))$;
2. for $T \ge 0$ and two functions $x$ and $y$ whose derivatives within $[0, T]$ at every
   $\sigma \in [0, T]$ are $v(\sigma, x(\sigma))$ and $v(\sigma, y(\sigma))$,
   $x(0) - y(0) = A_T\,(x(T) - y(T))$, where
   $A_T = (s_1^2/(s_1^2 + T^2))^{(1 + w)/2} ((s_0^2 + T^2)/s_0^2)^{w/2}$.

Source: derived here. -/
theorem exists_solution_and_sub_eq (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (∀ T xT : ℝ, ∃ x : ℝ → ℝ, x T = xT ∧
      ∀ σ, HasDerivAt x (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (x σ)) σ) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ x y : ℝ → ℝ,
      (∀ σ ∈ Icc 0 T,
        HasDerivWithinAt x (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (x σ)) (Icc 0 T) σ) →
      (∀ σ ∈ Icc 0 T,
        HasDerivWithinAt y (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (y σ)) (Icc 0 T) σ) →
      x 0 - y 0 = flowSlope w s₀ s₁ T * (x T - y T) :=
  ⟨exists_solution_aux hs₀ hs₁, fun _ hT _ _ hx hy => sub_eq_aux hs₀ hs₁ hT hx hy⟩

/-- **For $s_0, s_1 > 0$ and $T \ge 0$, the guided flow on $[0, T]$ multiplies the variance by the
square of the flow slope.** Let $w, \mu_0, \mu_1$ be real numbers, $s_0, s_1 > 0$, $T \ge 0$, $v$
the guided velocity, $(\Omega, P)$ a probability space and $X(\omega, \cdot)$, for every $\omega$, a
function whose derivative within $[0, T]$ at every $\sigma \in [0, T]$ is
$v(\sigma, X(\omega, \sigma))$, with $\omega \mapsto X(\omega, T)$ almost everywhere strongly
measurable. Then $\operatorname{Var} X(\cdot, 0) = A_T^2 \operatorname{Var} X(\cdot, T)$ with
$A_T = (s_1^2/(s_1^2 + T^2))^{(1 + w)/2} ((s_0^2 + T^2)/s_0^2)^{w/2}$; a random variable that is not
square integrable has variance $0$ by convention.

Source: derived here. -/
theorem variance_flow (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) (X : Ω → ℝ → ℝ)
    (hX : ∀ ω, ∀ σ ∈ Icc 0 T,
      HasDerivWithinAt (X ω) (guidedVelocity w μ₀ s₀ μ₁ s₁ σ (X ω σ)) (Icc 0 T) σ)
    (hXT : AEStronglyMeasurable (fun ω => X ω T) P) :
    variance (fun ω => X ω 0) P = flowSlope w s₀ s₁ T ^ 2 * variance (fun ω => X ω T) P := by
  obtain ⟨y, hyT, hy⟩ := exists_solution_aux (w := w) (μ₀ := μ₀) (μ₁ := μ₁) hs₀ hs₁ T 0
  have hrel : (fun ω => X ω 0) = fun ω => flowSlope w s₀ s₁ T * X ω T + y 0 := by
    funext ω
    have := sub_eq_aux hs₀ hs₁ hT (hX ω) (fun σ _ => (hy σ).hasDerivWithinAt)
    rw [hyT, sub_zero] at this
    linarith
  rw [hrel, variance_add_const (hXT.const_mul _), variance_const_mul]

-- The square of the flow slope, factored for the limit `T → ∞`.
private lemma flowSlope_sq_eq (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {T : ℝ} (hT : 0 < T) :
    flowSlope w s₀ s₁ T ^ 2 = s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w *
      (((s₁ ^ 2 + T ^ 2) / T ^ 2) ^ (-(1 + w)) * ((s₀ ^ 2 + T ^ 2) / T ^ 2) ^ w) / T ^ 2 := by
  have a0 : 0 < s₀ ^ 2 := by positivity
  have a1 : 0 < s₁ ^ 2 := by positivity
  have b0 : 0 < s₀ ^ 2 + T ^ 2 := by positivity
  have b1 : 0 < s₁ ^ 2 + T ^ 2 := by positivity
  have c : 0 < T ^ 2 := by positivity
  have sq : ∀ {z p : ℝ}, 0 ≤ z → (z ^ (p / 2)) ^ 2 = z ^ p := by
    intro z p hz
    rw [← rpow_natCast, ← rpow_mul hz]
    norm_num
  unfold flowSlope
  rw [mul_pow, sq (div_pos a1 b1).le, sq (div_pos b0 a0).le, div_rpow a1.le b1.le,
    div_rpow b0.le a0.le, div_rpow a1.le a0.le, div_rpow b1.le c.le, div_rpow b0.le c.le,
    rpow_neg b1.le, rpow_neg c.le, rpow_add a1, rpow_one, rpow_add b1, rpow_one, rpow_add c,
    rpow_one]
  have e1 := rpow_pos_of_pos a1 w
  have e2 := rpow_pos_of_pos a0 w
  have e3 := rpow_pos_of_pos b1 w
  have e4 := rpow_pos_of_pos b0 w
  have e5 := rpow_pos_of_pos c w
  field_simp

/-- **For $s_0, s_1 > 0$, a start whose variance $v(T)$ satisfies $v(T)/T^2 \to 1$ gives the output
variance $A_T^2 v(T) \to s_1^2 (s_1^2/s_0^2)^w$ as $T \to \infty$.** Let $w$ be a real number,
$s_0, s_1 > 0$, $A_T = (s_1^2/(s_1^2 + T^2))^{(1 + w)/2} ((s_0^2 + T^2)/s_0^2)^{w/2}$ and $v$ a real
function with $v(T)/T^2 \to 1$ as $T \to \infty$. Then $A_T^2\, v(T) \to s_1^2 (s_1^2/s_0^2)^w$ as
$T \to \infty$.

Source: in substance A. Bradley and P. Nakkiran, *Classifier-free guidance is a
predictor-corrector*, arXiv (2024), who compute, for one-dimensional Gaussian data with mean $0$,
the variance $s_1^2 (s_1^2/s_0^2)^w$ of the output of the guided probability-flow sampler started
from the noise law and compare it with the variance of the law proportional to
$p_1^{1 + w} p_0^{-w}$. Derived here: this limit for every start with $v(T)/T^2 \to 1$, with its
proof. -/
theorem tendsto_flowSlope_sq_mul (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {v : ℝ → ℝ}
    (hv : Tendsto (fun T => v T / T ^ 2) atTop (𝓝 1)) :
    Tendsto (fun T => flowSlope w s₀ s₁ T ^ 2 * v T) atTop
      (𝓝 (s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w)) := by
  have hr : ∀ s : ℝ, Tendsto (fun T : ℝ => (s ^ 2 + T ^ 2) / T ^ 2) atTop (𝓝 1) := by
    intro s
    have h0 : Tendsto (fun T : ℝ => s ^ 2 / T ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have := h0.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
    ring
  have hp : ∀ (s p : ℝ), Tendsto (fun T : ℝ => ((s ^ 2 + T ^ 2) / T ^ 2) ^ p) atTop (𝓝 1) := by
    intro s p
    have := ((continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto).comp (hr s)
    simpa [Function.comp_def] using this
  have hlim := ((tendsto_const_nhds (x := s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w)).mul
    ((hp s₁ (-(1 + w))).mul (hp s₀ w))).mul hv
  rw [mul_one, mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [flowSlope_sq_eq hs₀ hs₁ hT]
  have : (0 : ℝ) < T ^ 2 := by positivity
  field_simp

-- Strict concavity of `log` gives the sign of `w log r + log (1 + w (1 - r))`.
private lemma sign_aux {r w : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hd : 0 < 1 + w * (1 - r)) :
    (-1 < w → w < 0 → 0 < w * log r + log (1 + w * (1 - r))) ∧
    (0 < w ∨ w < -1 → w * log r + log (1 + w * (1 - r)) < 0) := by
  have hc := strictConcaveOn_log_Ioi
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · have := hc.2 (show r ∈ Ioi 0 from hr) (show (1 : ℝ) ∈ Ioi 0 from one_pos) hr1
      (show 0 < -w by linarith) (show 0 < 1 + w by linarith) (by ring)
    simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at this
    have e : -w * r + (1 + w) = 1 + w * (1 - r) := by ring
    rw [e] at this
    linarith
  · rcases h with h | h
    · have hne : r ≠ 1 + w * (1 - r) := by
        intro he
        have : (1 + w) * (1 - r) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact hr1 (by linarith)
      have h1w : 0 < 1 + w := by linarith
      have := hc.2 (show r ∈ Ioi 0 from hr) (show 1 + w * (1 - r) ∈ Ioi 0 from hd) hne
        (show 0 < w / (1 + w) by positivity) (show 0 < 1 / (1 + w) by positivity)
        (by field_simp; ring)
      simp only [smul_eq_mul] at this
      have e : w / (1 + w) * r + 1 / (1 + w) * (1 + w * (1 - r)) = 1 := by
        field_simp
        ring
      rw [e, log_one] at this
      have := mul_lt_mul_of_pos_left this h1w
      field_simp at this
      linarith
    · have hne : 1 + w * (1 - r) ≠ 1 := by
        intro he
        have : w * (1 - r) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact hr1 (by linarith)
      have hw0 : w ≠ 0 := by linarith
      have ha : 0 < -1 / w := by
        rw [neg_div, neg_pos]
        exact div_neg_of_pos_of_neg one_pos (by linarith)
      have hb : 0 < 1 + 1 / w := by
        have : -1 < 1 / w := by
          rw [lt_div_iff_of_neg (by linarith)]
          linarith
        linarith
      have := hc.2 (show 1 + w * (1 - r) ∈ Ioi 0 from hd) (show (1 : ℝ) ∈ Ioi 0 from one_pos) hne
        ha hb (by ring)
      simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at this
      have e : -1 / w * (1 + w * (1 - r)) + (1 + 1 / w) = r := by
        field_simp
        ring
      rw [e] at this
      have hnw : 0 < -w := by linarith
      have h2 := mul_lt_mul_of_pos_left this hnw
      have e2 : -w * (-1 / w * log (1 + w * (1 - r))) = log (1 + w * (1 - r)) := by
        field_simp
      linarith

-- Completing the square: the product of powers of the two Gaussian densities is a multiple of
-- the Gaussian density with mean `W m'` and variance `W`.
private lemma tilted_eq_gaussian (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hw : w * (s₁ ^ 2 - s₀ ^ 2) < s₀ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, gaussianPDFReal μ₁ (s₁ ^ 2).toNNReal x ^ (1 + w) *
      gaussianPDFReal μ₀ (s₀ ^ 2).toNNReal x ^ (-w) =
        C * gaussianPDFReal (1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2) *
          ((1 + w) * μ₁ / s₁ ^ 2 - w * μ₀ / s₀ ^ 2))
          (1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2)).toNNReal x := by
  have a0 : 0 < s₀ ^ 2 := by positivity
  have a1 : 0 < s₁ ^ 2 := by positivity
  set q : ℝ := (1 + w) / s₁ ^ 2 - w / s₀ ^ 2 with hq
  have hqpos : 0 < q := by
    have : q = (s₀ ^ 2 - w * (s₁ ^ 2 - s₀ ^ 2)) / (s₁ ^ 2 * s₀ ^ 2) := by
      rw [hq]
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) (by positivity)
  set m' : ℝ := (1 + w) * μ₁ / s₁ ^ 2 - w * μ₀ / s₀ ^ 2 with hm'
  set K : ℝ := (1 + w) * μ₁ ^ 2 / s₁ ^ 2 - w * μ₀ ^ 2 / s₀ ^ 2 with hK
  set m : ℝ := 1 / q * m' with hm
  have hp : ∀ (μ v x : ℝ), 0 < v → gaussianPDFReal μ v.toNNReal x =
      (√(2 * π * v))⁻¹ * exp (-(x - μ) ^ 2 / (2 * v)) := by
    intro μ v x hv
    rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
  set c₁ : ℝ := (√(2 * π * s₁ ^ 2))⁻¹ with hc₁
  set c₀ : ℝ := (√(2 * π * s₀ ^ 2))⁻¹ with hc₀
  have hc₁p : 0 < c₁ := by positivity
  have hc₀p : 0 < c₀ := by positivity
  have hW : 0 < 1 / q := by positivity
  have hsW : 0 < √(2 * π * (1 / q)) := by positivity
  refine ⟨c₁ ^ (1 + w) * c₀ ^ (-w) * exp (q * m ^ 2 / 2 - K / 2) * √(2 * π * (1 / q)),
    by positivity, fun x => ?_⟩
  rw [hp μ₁ (s₁ ^ 2) x a1, hp μ₀ (s₀ ^ 2) x a0, hp m (1 / q) x hW,
    mul_rpow hc₁p.le (exp_pos _).le, mul_rpow hc₀p.le (exp_pos _).le, ← exp_mul, ← exp_mul]
  have h1 : -(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w) + -(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w) =
      m' * x - K / 2 - q / 2 * x ^ 2 := by
    rw [hm', hK, hq]
    field_simp
    ring
  have hqm : q * m = m' := by
    rw [hm]
    field_simp
  have h2 : (q * m ^ 2 / 2 - K / 2) + -(x - m) ^ 2 / (2 * (1 / q)) =
      m' * x - K / 2 - q / 2 * x ^ 2 := by
    rw [show -(x - m) ^ 2 / (2 * (1 / q)) = -q * (x - m) ^ 2 / 2 by field_simp]
    linear_combination x * hqm
  have hE : -(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w) + -(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w) =
      (q * m ^ 2 / 2 - K / 2) + -(x - m) ^ 2 / (2 * (1 / q)) := by
    rw [h1, h2]
  have : c₁ ^ (1 + w) * exp (-(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w)) *
      (c₀ ^ (-w) * exp (-(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w))) =
      c₁ ^ (1 + w) * c₀ ^ (-w) *
        exp (-(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w) + -(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w)) := by
    rw [exp_add]
    ring
  rw [this, hE, exp_add]
  field_simp

/-- **For $s_0, s_1 > 0$ and $w(s_1^2 - s_0^2) < s_0^2$, the product $p_1^{1 + w} p_0^{-w}$ is a
positive multiple of the Gaussian density with variance $W = 1/((1 + w)/s_1^2 - w/s_0^2)$, and the
number $V = s_1^2 (s_1^2/s_0^2)^w$ equals $W$ when $s_1 = s_0$, $w = 0$ or $w = -1$; for
$s_1 \ne s_0$ it is larger than $W$ when $-1 < w < 0$ and smaller than $W$ when $w > 0$ or
$w < -1$.** Let $w, \mu_0, \mu_1$ be real numbers and $s_0, s_1 > 0$ with
$w(s_1^2 - s_0^2) < s_0^2$, let $p_i$ be the density of the Gaussian law with mean $\mu_i$ and
variance $s_i^2$, and put $W = 1/((1 + w)/s_1^2 - w/s_0^2)$,
$m = W((1 + w)\mu_1/s_1^2 - w\mu_0/s_0^2)$ and $V = s_1^2 (s_1^2/s_0^2)^w$. Then:

1. there is $C > 0$ with $p_1(x)^{1 + w} p_0(x)^{-w} = C\,\varphi(x)$ for every real $x$, where
   $\varphi$ is the density of the Gaussian law with mean $m$ and variance $W$;
2. if $s_1 = s_0$, $w = 0$ or $w = -1$, then $V = W$;
3. if $s_1 \ne s_0$ and $-1 < w < 0$, then $W < V$;
4. if $s_1 \ne s_0$ and $w > 0$ or $w < -1$, then $V < W$.

Source: item 1 is the one-dimensional case of the product formula for powers of Gaussian densities,
by completing the square. In substance, that guided samplers do not in general sample the law
proportional to $p_1^{1 + w} p_0^{-w}$ is shown in A. Bradley and P. Nakkiran, *Classifier-free
guidance is a predictor-corrector*, arXiv (2024). Derived here: the comparison in items 2 to 4 for
one-dimensional Gaussian data. -/
theorem flowVariance_cmp_tiltedVariance (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hw : w * (s₁ ^ 2 - s₀ ^ 2) < s₀ ^ 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, gaussianPDFReal μ₁ (s₁ ^ 2).toNNReal x ^ (1 + w) *
      gaussianPDFReal μ₀ (s₀ ^ 2).toNNReal x ^ (-w) =
        C * gaussianPDFReal (1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2) *
          ((1 + w) * μ₁ / s₁ ^ 2 - w * μ₀ / s₀ ^ 2))
          (1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2)).toNNReal x) ∧
    ((s₁ = s₀ ∨ w = 0 ∨ w = -1) →
      s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w = 1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2)) ∧
    (s₁ ≠ s₀ → -1 < w → w < 0 →
      1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2) < s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w) ∧
    (s₁ ≠ s₀ → (0 < w ∨ w < -1) →
      s₁ ^ 2 * (s₁ ^ 2 / s₀ ^ 2) ^ w < 1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2)) := by
  refine ⟨tilted_eq_gaussian hs₀ hs₁ hw, ?_⟩
  have a0 : 0 < s₀ ^ 2 := by positivity
  have a1 : 0 < s₁ ^ 2 := by positivity
  set r := s₁ ^ 2 / s₀ ^ 2 with hr_def
  have hr : 0 < r := div_pos a1 a0
  have hd : 0 < 1 + w * (1 - r) := by
    rw [hr_def]
    have : 1 + w * (1 - s₁ ^ 2 / s₀ ^ 2) = (s₀ ^ 2 - w * (s₁ ^ 2 - s₀ ^ 2)) / s₀ ^ 2 := by
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) a0
  have hq : (1 + w) / s₁ ^ 2 - w / s₀ ^ 2 = (1 + w * (1 - r)) / s₁ ^ 2 := by
    rw [hr_def]
    field_simp
    ring
  have hW : 1 / ((1 + w) / s₁ ^ 2 - w / s₀ ^ 2) = s₁ ^ 2 / (1 + w * (1 - r)) := by
    rw [hq]
    field_simp
  rw [hW]
  have hrw := rpow_pos_of_pos hr w
  -- `V < W` exactly when `r ^ w (1 + w (1 - r)) < 1`
  have hiff : (s₁ ^ 2 * r ^ w < s₁ ^ 2 / (1 + w * (1 - r)) ↔
      w * log r + log (1 + w * (1 - r)) < 0) ∧
      (s₁ ^ 2 / (1 + w * (1 - r)) < s₁ ^ 2 * r ^ w ↔
      0 < w * log r + log (1 + w * (1 - r))) := by
    have hexp : r ^ w * (1 + w * (1 - r)) = exp (w * log r + log (1 + w * (1 - r))) := by
      rw [exp_add, exp_log hd, rpow_def_of_pos hr, mul_comm (log r) w]
    constructor
    · rw [lt_div_iff₀ hd, mul_assoc, mul_lt_iff_lt_one_right a1, hexp, exp_lt_one_iff]
    · rw [div_lt_iff₀ hd, mul_assoc, lt_mul_iff_one_lt_right a1, hexp, one_lt_exp_iff]
  refine ⟨fun h => ?_, fun hne h1 h2 => ?_, fun hne h => ?_⟩
  · rcases h with h | h | h
    · have : r = 1 := by rw [hr_def, h]; field_simp
      rw [this, one_rpow]
      simp
    · rw [h, rpow_zero]
      simp
    · have hr0 := hr.ne'
      rw [h, rpow_neg_one, hr_def]
      field_simp
      ring
  · have hr1 : r ≠ 1 := by
      intro h
      apply hne
      have : s₁ ^ 2 = s₀ ^ 2 := by rw [hr_def] at h; field_simp at h; linarith
      nlinarith [sq_nonneg (s₁ - s₀), sq_nonneg (s₁ + s₀)]
    exact hiff.2.2 ((sign_aux hr hr1 hd).1 h1 h2)
  · have hr1 : r ≠ 1 := by
      intro h
      apply hne
      have : s₁ ^ 2 = s₀ ^ 2 := by rw [hr_def] at h; field_simp at h; linarith
      nlinarith [sq_nonneg (s₁ - s₀), sq_nonneg (s₁ + s₀)]
    exact hiff.1.2 ((sign_aux hr hr1 hd).2 h)

/-- **For $s_0, s_1 > 0$ and $w(s_1^2 - s_0^2) \ge s_0^2$, the product $p_1^{1 + w} p_0^{-w}$ of
powers of the two Gaussian densities is not integrable.** Let $w, \mu_0, \mu_1$ be real numbers and
$s_0, s_1 > 0$ with $w(s_1^2 - s_0^2) \ge s_0^2$, and let $p_i$ be the density of the Gaussian law
with mean $\mu_i$ and variance $s_i^2$. Then $x \mapsto p_1(x)^{1 + w} p_0(x)^{-w}$ is not
integrable on the real line.

Source: derived here. -/
theorem not_integrable_tilted (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hw : s₀ ^ 2 ≤ w * (s₁ ^ 2 - s₀ ^ 2)) :
    ¬ Integrable (fun x => gaussianPDFReal μ₁ (s₁ ^ 2).toNNReal x ^ (1 + w) *
      gaussianPDFReal μ₀ (s₀ ^ 2).toNNReal x ^ (-w)) := by
  intro hint
  have a0 : 0 < s₀ ^ 2 := by positivity
  have a1 : 0 < s₁ ^ 2 := by positivity
  have hp : ∀ (μ s x : ℝ), 0 < s → gaussianPDFReal μ (s ^ 2).toNNReal x =
      (√(2 * π * s ^ 2))⁻¹ * exp (-(x - μ) ^ 2 / (2 * s ^ 2)) := by
    intro μ s x hs
    rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity)]
  set c₁ : ℝ := (√(2 * π * s₁ ^ 2))⁻¹ with hc₁
  set c₀ : ℝ := (√(2 * π * s₀ ^ 2))⁻¹ with hc₀
  have hc₁p : 0 < c₁ := by positivity
  have hc₀p : 0 < c₀ := by positivity
  set m' : ℝ := (1 + w) * μ₁ / s₁ ^ 2 - w * μ₀ / s₀ ^ 2 with hm'
  set K : ℝ := (1 + w) * μ₁ ^ 2 / s₁ ^ 2 - w * μ₀ ^ 2 / s₀ ^ 2 with hK
  set q : ℝ := (1 + w) / s₁ ^ 2 - w / s₀ ^ 2 with hq
  have hq0 : q ≤ 0 := by
    have : q = (s₀ ^ 2 - w * (s₁ ^ 2 - s₀ ^ 2)) / (s₁ ^ 2 * s₀ ^ 2) := by
      rw [hq]
      field_simp
      ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  set κ : ℝ := c₁ ^ (1 + w) * c₀ ^ (-w) * exp (-K / 2) with hκ
  have hκp : 0 < κ := by positivity
  have hf : ∀ x, gaussianPDFReal μ₁ (s₁ ^ 2).toNNReal x ^ (1 + w) *
      gaussianPDFReal μ₀ (s₀ ^ 2).toNNReal x ^ (-w) =
      c₁ ^ (1 + w) * c₀ ^ (-w) *
        exp (-(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w) + -(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w)) := by
    intro x
    rw [hp μ₁ s₁ x hs₁, hp μ₀ s₀ x hs₀, mul_rpow hc₁p.le (exp_pos _).le,
      mul_rpow hc₀p.le (exp_pos _).le, ← exp_mul, ← exp_mul, exp_add]
    ring
  have hE : ∀ x, -(x - μ₁) ^ 2 / (2 * s₁ ^ 2) * (1 + w) + -(x - μ₀) ^ 2 / (2 * s₀ ^ 2) * (-w) =
      m' * x - K / 2 - q / 2 * x ^ 2 := by
    intro x
    rw [hm', hK, hq]
    field_simp
    ring
  set S : Set ℝ := if 0 ≤ m' then Ici 0 else Iic 0 with hS
  have hSsub : S ⊆ {x | κ ≤ ‖gaussianPDFReal μ₁ (s₁ ^ 2).toNNReal x ^ (1 + w) *
      gaussianPDFReal μ₀ (s₀ ^ 2).toNNReal x ^ (-w)‖} := by
    intro x hx
    have hmx : 0 ≤ m' * x := by
      by_cases h : 0 ≤ m'
      · simp only [hS, h, ↓reduceIte, mem_Ici] at hx
        exact mul_nonneg h hx
      · simp only [hS, h, ↓reduceIte, mem_Iic] at hx
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hx
    simp only [mem_ofPred_eq]
    rw [hf x, hE x, Real.norm_eq_abs, abs_of_pos (by positivity), hκ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.2
    nlinarith [sq_nonneg x]
  have hinf : volume S = ⊤ := by
    by_cases h : 0 ≤ m'
    · simp only [hS, h, ↓reduceIte, Real.volume_Ici]
    · simp only [hS, h, ↓reduceIte, Real.volume_Iic]
  have := hint.measure_norm_ge_lt_top hκp
  have := lt_of_le_of_lt (measure_mono hSsub) this
  rw [hinf] at this
  exact lt_irrefl _ this

end Cslib.MachineLearning.GuidedGaussianFlow
