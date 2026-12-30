/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Expectiles as Bayes estimators of the asymmetric squared loss

Let $\nu$ be a probability measure on $\mathbb{R}$ with a finite first moment and let
$0 < \tau < 1$. The $\tau$-expectile $e_\tau$ of $\nu$ is the root of the balance equation

$$\tau \int (\theta - e)^+ \, d\nu(\theta) = (1 - \tau) \int (e - \theta)^+ \, d\nu(\theta).$$

The asymmetric squared loss of predicting $y$ when the true value is $\theta$ is
$\tau (\theta - y)^2$ if $\theta \ge y$ and $(1 - \tau)(\theta - y)^2$ if $\theta < y$; it is an
element of $[0, \infty]$, as the squared and absolute losses of the Bayes estimators for squared
and absolute loss are. This file proves:

* the balance equation has exactly one root, since its left side minus its right side decreases
  with slope at least $\min(\tau, 1 - \tau)$ and is continuous;
* the expectile minimizes the expected asymmetric squared loss, and with a finite second moment
  the expected loss grows at least like $\min(\tau, 1 - \tau)(y - e_\tau)^2$, so the expectile is
  the unique minimizer;
* the $\frac12$-expectile is the mean;
* the expectile is nondecreasing in $\tau$, and increasing when $\nu$ is not a point mass.

## Implementation notes

The expectile is defined by Hilbert's choice operator applied to the balance equation, so it is a
root whenever one exists. The quadratic growth comes from integrating the pointwise inequality
$g(\theta - y) \ge g(\theta - e) - (y - e)\, g'(\theta - e) + \min(\tau, 1 - \tau)(y - e)^2$ for
$g(u) = \tau (u^+)^2 + (1 - \tau)(u^-)^2$, in which the integral of $g'(\theta - e)$ is twice the
balance at $e$.

## References

* W. K. Newey and J. L. Powell, *Asymmetric Least Squares Estimation and Testing*, Econometrica,
  1987 (not read; unverified), and M. Rowland, R. Dadashi, S. Kumar, R. Munos, M. G. Bellemare and
  W. Dabney, *Statistics and Samples in Distributional Reinforcement Learning*, ICML 2019
  (not read; unverified), as background on expectiles.
-/

@[expose] public section

namespace Cslib.MachineLearning.Expectile

open MeasureTheory Set Filter
open scoped ENNReal

/-- **Expectile.** Let $\nu$ be a measure on $\mathbb{R}$ and $\tau \in \mathbb{R}$. The
$\tau$-expectile of $\nu$ is a real number $e_\tau$ satisfying the balance equation
$$\tau \int \max(\theta - e_\tau, 0) \, d\nu(\theta)
  = (1 - \tau) \int \max(e_\tau - \theta, 0) \, d\nu(\theta),$$
chosen by Hilbert's choice operator among its roots; if the equation has no root, it is an
unspecified real number. The integrals are read as $0$ when they are not finite, so without a
finite first moment the value carries no meaning. For a probability measure with a finite first
moment and $0 < \tau < 1$ the root exists and is unique.

Source: derived here. Background: W. K. Newey and J. L. Powell, *Asymmetric Least Squares
Estimation and Testing*, Econometrica, 1987 (not read; unverified). -/
noncomputable def expectile (ν : Measure ℝ) (τ : ℝ) : ℝ :=
  Classical.epsilon fun e : ℝ => τ * ∫ θ, max (θ - e) 0 ∂ν = (1 - τ) * ∫ θ, max (e - θ) 0 ∂ν

-- The asymmetric squared loss of predicting `y` when the true value is `θ`, in `[0, ∞]`.
@[nolint docBlame]
noncomputable def expectileLoss (τ θ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((if θ < y then 1 - τ else τ) * (θ - y) ^ 2)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℝ}

/-! ### The balance function -/

-- The balance `ψ_τ(y) = τ ∫ (θ - y)⁺ - (1 - τ) ∫ (y - θ)⁺`.
private noncomputable def bal (ν : Measure ℝ) (τ y : ℝ) : ℝ :=
  τ * ∫ θ, max (θ - y) 0 ∂ν - (1 - τ) * ∫ θ, max (y - θ) 0 ∂ν

private theorem integrable_pos (hν : Integrable id ν) (y : ℝ) :
    Integrable (fun θ => max (θ - y) 0) ν :=
  (hν.sub (integrable_const y)).pos_part

private theorem integrable_neg (hν : Integrable id ν) (y : ℝ) :
    Integrable (fun θ => max (y - θ) 0) ν :=
  ((integrable_const y).sub hν).pos_part

private theorem bal_eq_integral (hν : Integrable id ν) (y : ℝ) :
    bal ν τ y = ∫ θ, (τ * max (θ - y) 0 - (1 - τ) * max (y - θ) 0) ∂ν := by
  rw [integral_sub ((integrable_pos hν y).const_mul τ) ((integrable_neg hν y).const_mul _),
    integral_const_mul, integral_const_mul, bal]

private theorem integral_const' (c : ℝ) : ∫ _ : ℝ, c ∂ν = c := by
  simp

-- Pointwise: the balance integrand decreases with slope between `min τ (1 - τ)` and `1`.
private theorem pointwise_bounds (h0 : 0 < τ) (h1 : τ < 1) {y y' : ℝ} (hy : y ≤ y') (θ : ℝ) :
    min τ (1 - τ) * (y' - y) ≤ (τ * max (θ - y) 0 - (1 - τ) * max (y - θ) 0) -
        (τ * max (θ - y') 0 - (1 - τ) * max (y' - θ) 0) ∧
      (τ * max (θ - y) 0 - (1 - τ) * max (y - θ) 0) -
        (τ * max (θ - y') 0 - (1 - τ) * max (y' - θ) 0) ≤ y' - y := by
  have hc1 := min_le_left τ (1 - τ)
  have hc2 := min_le_right τ (1 - τ)
  simp only [max_def]
  split_ifs <;> constructor <;> nlinarith

private theorem bal_bounds (hν : Integrable id ν) (h0 : 0 < τ) (h1 : τ < 1) {y y' : ℝ}
    (hy : y ≤ y') :
    min τ (1 - τ) * (y' - y) ≤ bal ν τ y - bal ν τ y' ∧ bal ν τ y - bal ν τ y' ≤ y' - y := by
  have hi : ∀ z, Integrable (fun θ => τ * max (θ - z) 0 - (1 - τ) * max (z - θ) 0) ν := fun z =>
    ((integrable_pos hν z).const_mul τ).sub ((integrable_neg hν z).const_mul _)
  have hd : bal ν τ y - bal ν τ y' = ∫ θ, ((τ * max (θ - y) 0 - (1 - τ) * max (y - θ) 0) -
      (τ * max (θ - y') 0 - (1 - τ) * max (y' - θ) 0)) ∂ν := by
    rw [integral_sub (hi y) (hi y'), bal_eq_integral hν, bal_eq_integral hν]
  rw [hd]
  constructor
  · have := integral_mono (integrable_const _) ((hi y).sub (hi y'))
      fun θ => (pointwise_bounds h0 h1 hy θ).1
    rwa [integral_const'] at this
  · have := integral_mono ((hi y).sub (hi y')) (integrable_const _)
      fun θ => (pointwise_bounds h0 h1 hy θ).2
    rwa [integral_const'] at this

private theorem continuous_bal (hν : Integrable id ν) (h0 : 0 < τ) (h1 : τ < 1) :
    Continuous (bal ν τ) := by
  refine (LipschitzWith.of_dist_le_mul fun y y' => ?_ : LipschitzWith 1 (bal ν τ)).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have hc : 0 ≤ min τ (1 - τ) := le_min h0.le (by linarith)
  rcases le_total y y' with h | h
  · have := bal_bounds hν h0 h1 h
    rw [abs_le, abs_of_nonpos (by linarith)]
    constructor <;> nlinarith
  · have := bal_bounds hν h0 h1 h
    rw [abs_le, abs_of_nonneg (by linarith)]
    constructor <;> nlinarith

private theorem exists_bal_eq_zero (hν : Integrable id ν) (h0 : 0 < τ) (h1 : τ < 1) :
    ∃ e, bal ν τ e = 0 := by
  set c := min τ (1 - τ)
  have hc : 0 < c := lt_min h0 (by linarith)
  set b := bal ν τ 0
  have hlo : 0 ≤ bal ν τ (min 0 (b / c)) := by
    have := (bal_bounds hν h0 h1 (min_le_left 0 (b / c))).1
    have hm : min 0 (b / c) ≤ b / c := min_le_right _ _
    have : c * min 0 (b / c) ≤ b := by
      have := mul_le_mul_of_nonneg_left hm hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rcases le_total 0 b with hb | hb
    · rw [min_eq_left (div_nonneg hb hc.le)] at *
      exact hb
    · nlinarith
  have hhi : bal ν τ (max 0 (b / c)) ≤ 0 := by
    have := (bal_bounds hν h0 h1 (le_max_left 0 (b / c))).1
    have hm : b / c ≤ max 0 (b / c) := le_max_right _ _
    have : b ≤ c * max 0 (b / c) := by
      have := mul_le_mul_of_nonneg_left hm hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    nlinarith
  have hab : min 0 (b / c) ≤ max 0 (b / c) := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨e, -, he⟩ := intermediate_value_Icc' hab (continuous_bal hν h0 h1).continuousOn
    ⟨hhi, hlo⟩
  exact ⟨e, he⟩

private theorem eq_of_bal_eq_zero (hν : Integrable id ν) (h0 : 0 < τ) (h1 : τ < 1) {e e' : ℝ}
    (he : bal ν τ e = 0) (he' : bal ν τ e' = 0) : e = e' := by
  have hc : 0 < min τ (1 - τ) := lt_min h0 (by linarith)
  rcases lt_trichotomy e e' with h | h | h
  · have := (bal_bounds hν h0 h1 h.le).1
    nlinarith
  · exact h
  · have := (bal_bounds hν h0 h1 h.le).1
    nlinarith

private theorem bal_expectile (hν : Integrable id ν) (h0 : 0 < τ) (h1 : τ < 1) :
    bal ν τ (expectile ν τ) = 0 := by
  obtain ⟨e, he⟩ := exists_bal_eq_zero hν h0 h1
  have : τ * ∫ θ, max (θ - expectile ν τ) 0 ∂ν = (1 - τ) * ∫ θ, max (expectile ν τ - θ) 0 ∂ν :=
    Classical.epsilon_spec (p := fun e : ℝ =>
      τ * ∫ θ, max (θ - e) 0 ∂ν = (1 - τ) * ∫ θ, max (e - θ) 0 ∂ν) ⟨e, sub_eq_zero.1 he⟩
  exact sub_eq_zero.2 this

/-! ### The asymmetric squared loss -/

-- Pointwise strong convexity of the asymmetric squared loss.
private theorem loss_ge (θ e y : ℝ) :
    (if θ < e then 1 - τ else τ) * (θ - e) ^ 2 -
        2 * (y - e) * (τ * max (θ - e) 0 - (1 - τ) * max (e - θ) 0) +
          min τ (1 - τ) * (y - e) ^ 2 ≤
      (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 := by
  have hc1 : 0 ≤ τ - min τ (1 - τ) := sub_nonneg.2 (min_le_left _ _)
  have hc2 : 0 ≤ 1 - τ - min τ (1 - τ) := sub_nonneg.2 (min_le_right _ _)
  rcases lt_or_ge θ e with hu | hu <;> rcases lt_or_ge θ y with hv | hv
  · simp only [hu, hv, ↓reduceIte, max_eq_right (by linarith : θ - e ≤ 0),
      max_eq_left (by linarith : 0 ≤ e - θ)]
    nlinarith [mul_nonneg hc2 (sq_nonneg (y - e))]
  · simp only [hu, not_lt.2 hv, ↓reduceIte, max_eq_right (by linarith : θ - e ≤ 0),
      max_eq_left (by linarith : 0 ≤ e - θ)]
    nlinarith [mul_nonneg hc1 (sq_nonneg (θ - y)), mul_nonneg hc2 (sq_nonneg (θ - e)),
      mul_nonneg (mul_nonneg hc2 (by linarith : (0 : ℝ) ≤ e - θ)) (by linarith : (0 : ℝ) ≤ θ - y)]
  · simp only [not_lt.2 hu, hv, ↓reduceIte, max_eq_left (by linarith : 0 ≤ θ - e),
      max_eq_right (by linarith : e - θ ≤ 0)]
    nlinarith [mul_nonneg hc2 (sq_nonneg (θ - y)), mul_nonneg hc1 (sq_nonneg (θ - e)),
      mul_nonneg (mul_nonneg hc1 (by linarith : (0 : ℝ) ≤ θ - e)) (by linarith : (0 : ℝ) ≤ y - θ)]
  · simp only [not_lt.2 hu, not_lt.2 hv, ↓reduceIte, max_eq_left (by linarith : 0 ≤ θ - e),
      max_eq_right (by linarith : e - θ ≤ 0)]
    nlinarith [mul_nonneg hc1 (sq_nonneg (y - e))]

private theorem measurable_loss (τ y : ℝ) :
    Measurable fun θ : ℝ => (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 :=
  (Measurable.ite measurableSet_Iio measurable_const measurable_const).mul (by fun_prop)

private theorem loss_nonneg (h0 : 0 < τ) (h1 : τ < 1) (θ y : ℝ) :
    0 ≤ (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 := by
  split_ifs
  · exact mul_nonneg (by linarith) (sq_nonneg _)
  · exact mul_nonneg h0.le (sq_nonneg _)

-- The weights lie in `[min τ (1 - τ), 1]`.
private theorem loss_bounds (h0 : 0 < τ) (h1 : τ < 1) (θ y : ℝ) :
    min τ (1 - τ) * (θ - y) ^ 2 ≤ (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 ∧
      (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 ≤ (θ - y) ^ 2 := by
  have hs := sq_nonneg (θ - y)
  split_ifs
  · exact ⟨mul_le_mul_of_nonneg_right (min_le_right _ _) hs, by nlinarith⟩
  · exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) hs, by nlinarith⟩

private theorem integrable_loss (h2 : MemLp id 2 ν) (h0 : 0 < τ) (h1 : τ < 1) (y : ℝ) :
    Integrable (fun θ => (if θ < y then 1 - τ else τ) * (θ - y) ^ 2) ν := by
  refine Integrable.mono' (h2.sub (memLp_const y)).integrable_sq
    (measurable_loss τ y).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg h0 h1 θ y)]
  exact (loss_bounds h0 h1 θ y).2

-- The integrated quadratic growth, in real numbers.
private theorem integral_loss_ge (hν : Integrable id ν) (h2 : MemLp id 2 ν) (h0 : 0 < τ)
    (h1 : τ < 1) (y : ℝ) :
    ∫ θ, (if θ < expectile ν τ then 1 - τ else τ) * (θ - expectile ν τ) ^ 2 ∂ν +
        min τ (1 - τ) * (y - expectile ν τ) ^ 2 ≤
      ∫ θ, (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 ∂ν := by
  set e := expectile ν τ
  have hlin : Integrable (fun θ => τ * max (θ - e) 0 - (1 - τ) * max (e - θ) 0) ν :=
    ((integrable_pos hν e).const_mul τ).sub ((integrable_neg hν e).const_mul _)
  have hA : Integrable (fun θ => (if θ < e then 1 - τ else τ) * (θ - e) ^ 2 -
      2 * (y - e) * (τ * max (θ - e) 0 - (1 - τ) * max (e - θ) 0)) ν :=
    (integrable_loss h2 h0 h1 e).sub (hlin.const_mul (2 * (y - e)))
  have hmono := integral_mono (f := fun θ => ((if θ < e then 1 - τ else τ) * (θ - e) ^ 2 -
      2 * (y - e) * (τ * max (θ - e) 0 - (1 - τ) * max (e - θ) 0)) +
        min τ (1 - τ) * (y - e) ^ 2)
    (hA.add (integrable_const (min τ (1 - τ) * (y - e) ^ 2)))
    (integrable_loss h2 h0 h1 y) fun θ => by
      have := loss_ge (τ := τ) θ e y
      linarith
  rw [integral_add hA (integrable_const _),
    integral_sub (integrable_loss h2 h0 h1 e) (hlin.const_mul _), integral_const_mul,
    ← bal_eq_integral hν, bal_expectile hν h0 h1, integral_const'] at hmono
  linarith

/-! ### The main theorem -/

/-- **Expectiles are the Bayes estimators of the asymmetric squared loss.** Let $\nu$ be a
probability measure on $\mathbb{R}$ with a finite first moment, let $0 < \tau < 1$, and let
$e_\tau$ be the $\tau$-expectile of $\nu$. For $y \in \mathbb{R}$, let
$R(y) = \int \ell_\tau(\theta, y) \, d\nu(\theta) \in [0, \infty]$ be the expected asymmetric
squared loss, where $\ell_\tau(\theta, y) = \tau (\theta - y)^2$ if $\theta \ge y$ and
$\ell_\tau(\theta, y) = (1 - \tau)(\theta - y)^2$ if $\theta < y$. Write
$c = \min(\tau, 1 - \tau)$. Then:

1. $e_\tau$ is the unique real number $e$ with
   $\tau \int \max(\theta - e, 0) \, d\nu(\theta) =
   (1 - \tau) \int \max(e - \theta, 0) \, d\nu(\theta)$;
2. $R(e_\tau) \le R(y)$ for every $y \in \mathbb{R}$;
3. if $\nu$ also has a finite second moment, then $R(e_\tau) < \infty$,
   $R(e_\tau) + c\,(y - e_\tau)^2 \le R(y)$ for every $y$, and $e_\tau$ is the only minimizer of
   $R$;
4. the $\frac12$-expectile is the mean: $e_{1/2} = \int \theta \, d\nu(\theta)$;
5. for $\tau \le \tau' < 1$, $e_\tau \le e_{\tau'}$; and if $\nu$ is not concentrated at a single
   point, then $e_\tau < e_{\tau'}$ for $\tau < \tau' < 1$.

Source: derived here. Background: W. K. Newey and J. L. Powell, *Asymmetric Least Squares
Estimation and Testing*, Econometrica, 1987 (not read; unverified); M. Rowland, R. Dadashi,
S. Kumar, R. Munos, M. G. Bellemare and W. Dabney, *Statistics and Samples in Distributional
Reinforcement Learning*, ICML 2019 (not read; unverified). -/
theorem expectile_spec (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    (τ * ∫ θ, max (θ - expectile ν τ) 0 ∂ν = (1 - τ) * ∫ θ, max (expectile ν τ - θ) 0 ∂ν ∧
      ∀ e, τ * ∫ θ, max (θ - e) 0 ∂ν = (1 - τ) * ∫ θ, max (e - θ) 0 ∂ν →
        e = expectile ν τ) ∧
    (∀ y, ∫⁻ θ, expectileLoss τ θ (expectile ν τ) ∂ν ≤ ∫⁻ θ, expectileLoss τ θ y ∂ν) ∧
    (MemLp id 2 ν →
      ∫⁻ θ, expectileLoss τ θ (expectile ν τ) ∂ν < ∞ ∧
      (∀ y, ∫⁻ θ, expectileLoss τ θ (expectile ν τ) ∂ν +
          ENNReal.ofReal (min τ (1 - τ) * (y - expectile ν τ) ^ 2) ≤
        ∫⁻ θ, expectileLoss τ θ y ∂ν) ∧
      ∀ y, ∫⁻ θ, expectileLoss τ θ y ∂ν ≤ ∫⁻ θ, expectileLoss τ θ (expectile ν τ) ∂ν →
        y = expectile ν τ) ∧
    expectile ν (1 / 2) = ∫ θ, θ ∂ν ∧
    (∀ τ', τ ≤ τ' → τ' < 1 → expectile ν τ ≤ expectile ν τ') ∧
    ((∀ c, ¬ ∀ᵐ θ ∂ν, θ = c) → ∀ τ', τ < τ' → τ' < 1 → expectile ν τ < expectile ν τ') := by
  have hc : 0 < min τ (1 - τ) := lt_min h0 (by linarith)
  have hbal := bal_expectile hν h0 h1
  -- the lintegral of the loss is the real integral, when integrable
  have hlint : ∀ y, MemLp id 2 ν → ∫⁻ θ, expectileLoss τ θ y ∂ν =
      ENNReal.ofReal (∫ θ, (if θ < y then 1 - τ else τ) * (θ - y) ^ 2 ∂ν) := fun y h2 => by
    simp only [expectileLoss]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_loss h2 h0 h1 y)
      (ae_of_all _ fun θ => loss_nonneg h0 h1 θ y)]
  have hgrowth : MemLp id 2 ν → ∀ y, ∫⁻ θ, expectileLoss τ θ (expectile ν τ) ∂ν +
      ENNReal.ofReal (min τ (1 - τ) * (y - expectile ν τ) ^ 2) ≤
        ∫⁻ θ, expectileLoss τ θ y ∂ν := fun h2 y => by
    rw [hlint _ h2, hlint _ h2, ← ENNReal.ofReal_add
      (integral_nonneg fun θ => loss_nonneg h0 h1 θ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (integral_loss_ge hν h2 h0 h1 y)
  -- monotonicity in `τ`: the balance increases with `τ`
  have hbal_mono : ∀ τ' y, bal ν τ' y - bal ν τ y =
      (τ' - τ) * (∫ θ, max (θ - y) 0 ∂ν + ∫ θ, max (y - θ) 0 ∂ν) := fun τ' y => by
    simp only [bal]; ring
  have hmono : ∀ τ', τ ≤ τ' → τ' < 1 → expectile ν τ ≤ expectile ν τ' := by
    intro τ' hτ hτ'
    have h0' : 0 < τ' := h0.trans_le hτ
    have hc' : 0 < min τ' (1 - τ') := lt_min h0' (by linarith)
    have hge : 0 ≤ bal ν τ' (expectile ν τ) := by
      have := hbal_mono τ' (expectile ν τ)
      have hP := integral_nonneg (μ := ν) fun θ : ℝ => le_max_right (θ - expectile ν τ) 0
      have hN := integral_nonneg (μ := ν) fun θ : ℝ => le_max_right (expectile ν τ - θ) 0
      nlinarith
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    have := (bal_bounds hν h0' hτ' hlt.le).1
    have := bal_expectile hν h0' hτ'
    nlinarith
  refine ⟨⟨sub_eq_zero.1 hbal, fun e he =>
      eq_of_bal_eq_zero hν h0 h1 (sub_eq_zero.2 he) hbal⟩, fun y => ?_, fun h2 => ?_, ?_,
    hmono, fun hnc τ' hτ hτ' => ?_⟩
  · -- the expectile minimizes, with or without a second moment
    by_cases htop : ∫⁻ θ, expectileLoss τ θ y ∂ν = ∞
    · rw [htop]; exact le_top
    have hint : Integrable (fun θ => (if θ < y then 1 - τ else τ) * (θ - y) ^ 2) ν := by
      refine ⟨(measurable_loss τ y).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun θ => loss_nonneg h0 h1 θ y)]
      exact lt_top_iff_ne_top.mpr htop
    have hsq : Integrable (fun θ : ℝ => (θ - y) ^ 2) ν := by
      refine Integrable.mono' (hint.div_const (min τ (1 - τ))) (by fun_prop)
        (ae_of_all _ fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_div_iff₀ hc, mul_comm]
      exact (loss_bounds h0 h1 θ y).1
    have hmem : MemLp (fun θ : ℝ => θ - y) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq
    have h2 : MemLp id 2 ν := by
      convert hmem.add (memLp_const y) using 1
      funext θ
      simp
    exact le_trans le_self_add (hgrowth h2 y)
  · refine ⟨by rw [hlint _ h2]; exact ENNReal.ofReal_lt_top, hgrowth h2, fun y hy => ?_⟩
    have h := hgrowth h2 y
    rw [hlint _ h2, hlint _ h2] at hy h
    have hle := integral_loss_ge hν h2 h0 h1 y
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun θ => loss_nonneg h0 h1 θ _)).1 hy
    have hsq : (y - expectile ν τ) ^ 2 ≤ 0 := by
      by_contra hpos
      have hpos := lt_of_not_ge hpos
      nlinarith
    nlinarith [sq_nonneg (y - expectile ν τ)]
  · -- the `1/2`-expectile is the mean
    have h0' : (0 : ℝ) < 1 / 2 := by norm_num
    have h1' : (1 : ℝ) / 2 < 1 := by norm_num
    have hm : bal ν (1 / 2) (∫ θ, θ ∂ν) = 0 := by
      set m := ∫ θ, θ ∂ν with hm_def
      have hdiff : ∫ θ, max (θ - m) 0 ∂ν - ∫ θ, max (m - θ) 0 ∂ν = 0 := by
        rw [← integral_sub (integrable_pos hν m) (integrable_neg hν m)]
        have : (fun θ : ℝ => max (θ - m) 0 - max (m - θ) 0) = fun θ => θ - m := by
          funext θ
          simp only [max_def]
          split_ifs <;> linarith
        rw [this, integral_sub (f := fun θ => θ) hν (integrable_const m), integral_const',
          ← hm_def, sub_self]
      simp only [bal]
      linarith
    exact eq_of_bal_eq_zero hν h0' h1' (bal_expectile hν h0' h1') hm
  · -- strict monotonicity when `ν` is not a point mass
    have h0' : 0 < τ' := h0.trans hτ
    set e := expectile ν τ
    have hpos : 0 < ∫ θ, max (θ - e) 0 ∂ν + ∫ θ, max (e - θ) 0 ∂ν := by
      rw [← integral_add (integrable_pos hν e) (integrable_neg hν e)]
      have hnn : 0 ≤ fun θ : ℝ => max (θ - e) 0 + max (e - θ) 0 := fun θ =>
        add_nonneg (le_max_right _ _) (le_max_right _ _)
      refine lt_of_le_of_ne (integral_nonneg hnn) fun h => hnc e ?_
      have := (integral_eq_zero_iff_of_nonneg hnn
        ((integrable_pos hν e).add (integrable_neg hν e))).1 h.symm
      filter_upwards [this] with θ hθ
      simp only [Pi.zero_apply] at hθ
      have ha := le_max_left (θ - e) 0
      have hb := le_max_left (e - θ) 0
      have hc := le_max_right (θ - e) 0
      have hd := le_max_right (e - θ) 0
      linarith
    have hgt : 0 < bal ν τ' e := by
      have := hbal_mono τ' e
      nlinarith
    refine lt_of_le_of_ne (hmono τ' hτ.le hτ') fun heq => ?_
    have := bal_expectile hν h0' hτ'
    rw [← heq] at this
    linarith

end Cslib.MachineLearning.Expectile
