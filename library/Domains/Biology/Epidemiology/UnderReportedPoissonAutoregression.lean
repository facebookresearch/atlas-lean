/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SampleCorrelation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consequences of under-reporting in count autoregressions

True case counts $X_t$ follow the Poisson autoregression
$X_t\mid X_{t-1}\sim\mathrm{Pois}(\nu+\phi X_{t-1})$ with $\nu>0$ and $0<\phi<1$, started from
a stationary law, and the reported counts are binomially thinned,
$Y_t\mid X_t\sim\mathrm{Bin}(X_t,\pi)$ with reporting probability $0<\pi\le1$
(`IsThinnedPoissonAutoregression`). An analyst who ignores under-reporting fits the Poisson
autoregression to $y_0,\dots,y_{T-1}$ by the moment estimators $\hat\phi$, the sample lag-one
autocorrelation (`sampleLagOneAutocorrelation`), and $\hat\nu=\bar y(1-\hat\phi)$
(`naiveNuEstimate`). The source gives their limits as $\tilde\tau\phi$ (`phiLimit`) and
$(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ (`nuLimit`), with the attenuation factor
$\tilde\tau=\pi/(\pi+(1-\pi)(1-\phi^2))$ (`tauTilde`).

This file proves the deterministic properties of these limits:

* `tauTilde_eq_one_sub`: $\tilde\tau=1-(1-\pi)\tilde\mu/\tilde\sigma^2$, with
  $\tilde\mu=\pi\mu$, $\tilde\sigma^2=\pi^2\sigma^2+\pi(1-\pi)\mu$, $\mu=\nu/(1-\phi)$ and
  $\sigma^2=\mu/(1-\phi^2)$;
* `phiLimit_lt` and `strictMonoOn_phiLimit`: $\tilde\tau\phi<\phi$ for $\pi<1$, and the
  autoregressive limit increases with $\pi$;
* `lt_nuLimit_iff` and `one_lt_sq_add_mul_iff`: for $\pi<1$ the endemic-rate limit exceeds
  $\nu$ exactly when $\phi^2+\pi\phi>1$, that is, $\phi>(\sqrt{\pi^2+4}-\pi)/2$;
* `hasDerivAt_nuLimit`, `deriv_nuLimit_neg_iff`, `tendsto_deriv_nuLimit_one` and
  `nuLimit_lt_and_deriv_pos`: the sign of the derivative in $\pi$ of the endemic-rate limit,
  its value $(1-\phi-\phi^2)\nu$ as $\pi\to1$, and, for $\phi<(\sqrt5-1)/2$, a limit below
  $\nu$ that falls as reporting worsens.

The convergence of the estimators to these limits is the wanted statement
`naive_poissonAutoregression_limits` of
`WantedExt.Biology.Epidemiology.UnderReportedPoissonAutoregressionWanted`.

Source: J. J. Slater and S. G. Bebeziqi, “Modelling under-reported data: pitfalls of naïve
approaches and a new statistical framework for epidemic curve reconstruction”, *Journal of the
Royal Statistical Society Series A* (2026), qnag106, Section 2, Equations (1)–(4),
Propositions 1–2 and Appendix A, <https://doi.org/10.1093/jrsssa/qnag106>; preprint
arXiv:2509.10668. The threshold and the derivative condition are the corrected forms: the
source's Appendix A.1 flips the sign of one term, which yields a different square-root
threshold, and its Proposition 2 states the derivative condition with the inequality reversed.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression

open MeasureTheory ProbabilityTheory Finset Filter
open MathlibExt.Probability.Statistics.SampleCorrelation (sampleMean)
open scoped NNReal unitInterval Topology

/-! ### The binomially thinned Poisson autoregression -/

/-- **Binomially thinned stationary Poisson autoregression.** Under the measure $P$, the true
counts $X_0,X_1,\dots$ and the reported counts $Y_0,Y_1,\dots$ (natural numbers) form the model

$$X_t\mid X_{t-1}\sim\mathrm{Pois}(\nu+\phi X_{t-1}),\qquad Y_t\mid X_t\sim\mathrm{Bin}(X_t,\pi),$$

with endemic import rate $\nu\ge0$, autoregressive coefficient (reproduction number)
$\phi\ge0$ and reporting probability $\pi\in[0,1]$, started from a stationary law of $X$:

* every $X_t$ and $Y_t$ is measurable;
* for every $T$ and all values $x_0,\dots,x_T$ and $y_0,\dots,y_T$,

    $$P(X_t=x_t,\ Y_t=y_t\text{ for }t\le T)=P(X_0=x_0)\prod_{t<T}\mathrm{Pois}(\nu+\phi
    x_t)\{x_{t+1}\}\prod_{t\le T}\mathrm{Bin}(x_t,\pi)\{y_t\},$$

  that is, $X$ is a Markov chain with these Poisson transitions and, given $X$, the reports are
  independent, each $Y_t$ binomial with $X_t$ trials;
* $X_1$ has the law of $X_0$ (the chain starts from a stationary law).

The predicate imposes no condition on $\nu$, $\phi$ or $\pi$; the source takes $\nu>0$,
$0<\phi<1$ and $0<\pi\le1$.

Source: Slater and Bebeziqi, JRSS A (2026), Equations (1) and (2). -/
structure IsThinnedPoissonAutoregression {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℕ → Ω → ℕ) (ν φ : ℝ≥0) (π : I) : Prop where
  measurable_X : ∀ t, Measurable (X t)
  measurable_Y : ∀ t, Measurable (Y t)
  joint_real : ∀ (T : ℕ) (x y : ℕ → ℕ),
    P.real {ω | ∀ t ≤ T, X t ω = x t ∧ Y t ω = y t} =
      P.real {ω | X 0 ω = x 0} *
        (∏ t ∈ range T, (poissonMeasure (ν + φ * x t)).real {x (t + 1)}) *
        ∏ t ∈ range (T + 1), (binomial (x t) π).real {y t}
  stationary : ∀ n : ℕ, P.real {ω | X 1 ω = n} = P.real {ω | X 0 ω = n}

/-! ### The naive estimators -/

/-- **Sample lag-one autocorrelation.** For the first $T$ observations $y_0,\dots,y_{T-1}$ with
sample mean $\bar y=T^{-1}\sum_{t<T}y_t$ (`sampleMean`, $0$ for $T=0$),

$$r_1=\frac{\sum_{t=0}^{T-2}(y_t-\bar y)(y_{t+1}-\bar y)}{\sum_{t=0}^{T-1}(y_t-\bar y)^2},$$

which is $0$ when the denominator vanishes (all observations equal, or $T=0$). Fitting the
Poisson autoregression as if reporting were complete, $\hat\phi=r_1$ is the moment estimator of
$\phi$. -/
noncomputable def sampleLagOneAutocorrelation (y : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ range (T - 1), (y t - sampleMean y T) * (y (t + 1) - sampleMean y T)) /
    ∑ t ∈ range T, (y t - sampleMean y T) ^ 2

/-- **Naive endemic-rate estimate.** The moment estimator $\hat\nu=\bar y(1-\hat\phi)$ of the
endemic import rate when the Poisson autoregression is fitted to $y_0,\dots,y_{T-1}$ as if
reporting were complete, with $\hat\phi$ the sample lag-one autocorrelation. -/
noncomputable def naiveNuEstimate (y : ℕ → ℝ) (T : ℕ) : ℝ :=
  sampleMean y T * (1 - sampleLagOneAutocorrelation y T)

/-! ### The limits of the naive estimators -/

/-- **Attenuation factor.** For reporting probability $\pi$ and autoregressive coefficient
$\phi$, $\tilde\tau=\pi/(\pi+(1-\pi)(1-\phi^2))$; in the source, binomial thinning multiplies
the lag-one autocorrelation by $\tilde\tau$ ($\tilde\rho(1)=\tilde\tau\phi$). -/
noncomputable def tauTilde (π φ : ℝ) : ℝ :=
  π / (π + (1 - π) * (1 - φ ^ 2))

/-- **Limit of the naive autoregressive estimate.** $\tilde\tau\phi$, the source's lag-one
autocorrelation $\tilde\rho(1)$ of the reported counts. -/
noncomputable def phiLimit (π φ : ℝ) : ℝ :=
  tauTilde π φ * φ

/-- **Limit of the naive endemic-rate estimate.** $(1-\tilde\tau\phi)\,\pi\nu/(1-\phi)$, that is
$\tilde\mu(1-\tilde\tau\phi)$ with $\tilde\mu=\pi\nu/(1-\phi)$, the source's mean of the
reported counts. -/
noncomputable def nuLimit (π φ ν : ℝ) : ℝ :=
  (1 - tauTilde π φ * φ) * (π * ν / (1 - φ))

/-- **Derivative of the limit of the naive endemic-rate estimate.** The value at $\pi$ of the
derivative in $\pi$ of `nuLimit`:

$$\frac{\nu}{1-\phi}\Bigl(1-\frac{\phi\pi\,(2(1-\phi^2)+\pi\phi^2)}{(\pi+(1-\pi)(1-\phi^2))^2}
\Bigr)$$

(`hasDerivAt_nuLimit`). -/
noncomputable def nuLimitDeriv (π φ ν : ℝ) : ℝ :=
  ν / (1 - φ) * (1 - φ * π * (2 * (1 - φ ^ 2) + π * φ ^ 2) / (π + (1 - π) * (1 - φ ^ 2)) ^ 2)

/-- **Sign polynomial of the derivative.** For $\pi$ and $\phi$,

$$(1-\phi)\Bigl(\frac{\pi}{1-\phi^2}\Bigr)^2+(2-2\pi-2\phi+\phi\pi)\frac{\pi}{1-\phi^2}
+(1-\pi)^2.$$

For $\pi\ge0$, $0\le\phi<1$ and $\nu>0$, the derivative in $\pi$ of `nuLimit` is negative exactly
when this polynomial is (`deriv_nuLimit_neg_iff`).

Source: Slater and Bebeziqi, JRSS A (2026), Proposition 2, where the condition appears with the
inequality reversed. -/
noncomputable def derivSignPoly (π φ : ℝ) : ℝ :=
  (1 - φ) * (π / (1 - φ ^ 2)) ^ 2 + (2 - 2 * π - 2 * φ + φ * π) * (π / (1 - φ ^ 2)) +
    (1 - π) ^ 2

/-! ### Properties of the limits -/

private theorem denom_eq (π φ : ℝ) :
    π + (1 - π) * (1 - φ ^ 2) = (1 - φ ^ 2) + π * φ ^ 2 := by
  ring

private theorem one_sub_sq_pos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) : 0 < 1 - φ ^ 2 := by
  nlinarith

private theorem denom_pos {π φ : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    0 < π + (1 - π) * (1 - φ ^ 2) := by
  rw [denom_eq]
  have := one_sub_sq_pos hφ₀ hφ₁
  positivity

/-- **The attenuation factor from the moments.** For $\pi>0$, $\nu>0$ and $0\le\phi<1$, write
$\mu=\nu/(1-\phi)$, $\sigma^2=\mu/(1-\phi^2)$, $\tilde\mu=\pi\mu$ and
$\tilde\sigma^2=\pi^2\sigma^2+\pi(1-\pi)\mu$ (in the source, the stationary means and variances
of the true and the reported counts). Then

$$\tilde\tau=1-(1-\pi)\frac{\tilde\mu}{\tilde\sigma^2}.$$

Source: Slater and Bebeziqi, JRSS A (2026), Equation (4) and Proposition 1. -/
theorem tauTilde_eq_one_sub {π φ ν : ℝ} (hπ : 0 < π) (hν : 0 < ν) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    tauTilde π φ =
      1 - (1 - π) * (π * (ν / (1 - φ))) /
        (π ^ 2 * (ν / (1 - φ) / (1 - φ ^ 2)) + π * (1 - π) * (ν / (1 - φ))) := by
  have h1 : 0 < 1 - φ := by linarith
  have h2 := one_sub_sq_pos hφ₀ hφ₁
  have h3 := denom_pos hπ.le hφ₀ hφ₁
  have h4 : π ^ 2 * (ν / (1 - φ) / (1 - φ ^ 2)) + π * (1 - π) * (ν / (1 - φ)) =
      π * ν / ((1 - φ) * (1 - φ ^ 2)) * (π + (1 - π) * (1 - φ ^ 2)) := by
    field_simp
  rw [h4, tauTilde]
  field_simp
  ring

/-- **The autoregressive limit is below $\phi$.** For $0<\pi<1$ and $0<\phi<1$,
$\tilde\tau\phi<\phi$.

Source: Slater and Bebeziqi, JRSS A (2026), Section 2, Equation (5). -/
theorem phiLimit_lt {π φ : ℝ} (hπ₀ : 0 < π) (hπ₁ : π < 1) (hφ₀ : 0 < φ) (hφ₁ : φ < 1) :
    phiLimit π φ < φ := by
  have hd := denom_pos hπ₀.le hφ₀.le hφ₁
  have h2 := one_sub_sq_pos hφ₀.le hφ₁
  have ht : tauTilde π φ < 1 := by
    rw [tauTilde, div_lt_one hd]
    nlinarith
  exact mul_lt_of_lt_one_left hφ₀ ht

/-- **The autoregressive limit increases with reporting.** For $0<\phi<1$, the map
$\pi\mapsto\tilde\tau\phi$ is strictly increasing on $(0,1]$.

Source: Slater and Bebeziqi, JRSS A (2026), Section 2, Equation (5). -/
theorem strictMonoOn_phiLimit {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < 1) :
    StrictMonoOn (fun π => phiLimit π φ) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have h2 := one_sub_sq_pos hφ₀.le hφ₁
  have hda := denom_pos ha.1.le hφ₀.le hφ₁
  have hdb := denom_pos hb.1.le hφ₀.le hφ₁
  simp only [phiLimit, tauTilde]
  refine mul_lt_mul_of_pos_right ?_ hφ₀
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith

/-- **Excess of the endemic-rate limit.** Derived here: for $0\le\phi<1$ and $\pi\ge0$,

$$\frac{(1-\tilde\tau\phi)\pi\nu}{1-\phi}-\nu=
\frac{(1-\pi)(\phi^2+\pi\phi-1)\,\nu}{\pi+(1-\pi)(1-\phi^2)}.$$ -/
theorem nuLimit_sub {π φ ν : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    nuLimit π φ ν - ν =
      (1 - π) * (φ ^ 2 + π * φ - 1) * ν / (π + (1 - π) * (1 - φ ^ 2)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hd := (denom_pos hπ hφ₀ hφ₁).ne'
  rw [nuLimit, tauTilde]
  field_simp
  ring

/-- **When the endemic rate is overestimated.** For $0<\pi<1$, $0\le\phi<1$ and $\nu>0$, the
limit $(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ of $\hat\nu$ exceeds $\nu$ if and only if
$\phi^2+\pi\phi>1$.

Source: Slater and Bebeziqi, JRSS A (2026), Proposition 1 and Appendix A.1, with the sign slip of
Appendix A.1 corrected. -/
theorem lt_nuLimit_iff {π φ ν : ℝ} (hπ₀ : 0 < π) (hπ₁ : π < 1) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1)
    (hν : 0 < ν) : ν < nuLimit π φ ν ↔ 1 < φ ^ 2 + π * φ := by
  have hd := denom_pos hπ₀.le hφ₀ hφ₁
  have h1 : 0 < 1 - π := by linarith
  rw [← sub_pos, nuLimit_sub hπ₀.le hφ₀ hφ₁, div_pos_iff_of_pos_right hd, mul_assoc,
    mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_right hν, sub_pos]

/-- **The overestimation threshold.** For $\pi\ge0$ and $\phi>0$,
$\phi^2+\pi\phi>1$ if and only if $\phi>(\sqrt{\pi^2+4}-\pi)/2$, the positive root of
$\phi^2+\pi\phi=1$. Derived here: the source's Appendix A.1 reaches a different threshold after
a sign slip. -/
theorem one_lt_sq_add_mul_iff {π φ : ℝ} (hπ : 0 ≤ π) (hφ : 0 < φ) :
    1 < φ ^ 2 + π * φ ↔ (Real.sqrt (π ^ 2 + 4) - π) / 2 < φ := by
  set s := Real.sqrt (π ^ 2 + 4) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = π ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsp : π < s := by nlinarith
  have key : φ ^ 2 + π * φ - 1 = (φ - (s - π) / 2) * (φ + (s - π) / 2 + π) := by
    nlinarith
  have hpos : 0 < φ + (s - π) / 2 + π := by linarith
  constructor
  · intro h
    have : 0 < (φ - (s - π) / 2) * (φ + (s - π) / 2 + π) := by linarith
    have := (mul_pos_iff_of_pos_right hpos).mp this
    linarith
  · intro h
    have : 0 < (φ - (s - π) / 2) * (φ + (s - π) / 2 + π) := mul_pos (by linarith) hpos
    linarith

/-- **Derivative of the endemic-rate limit.** Derived here: for $\pi\ge0$ and $0\le\phi<1$, the
map $\pi\mapsto(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ has derivative `nuLimitDeriv π φ ν` at $\pi$. -/
theorem hasDerivAt_nuLimit {π φ ν : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    HasDerivAt (fun p => nuLimit p φ ν) (nuLimitDeriv π φ ν) π := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hd := (denom_pos hπ hφ₀ hφ₁).ne'
  have hD : HasDerivAt (fun p : ℝ => p + (1 - p) * (1 - φ ^ 2)) (φ ^ 2) π := by
    have := (hasDerivAt_id' π).add (((hasDerivAt_const π (1 : ℝ)).sub
      (hasDerivAt_id' π)).mul_const (1 - φ ^ 2))
    convert this using 1
    ring
  have hτ : HasDerivAt (fun p : ℝ => tauTilde p φ)
      ((1 * (π + (1 - π) * (1 - φ ^ 2)) - π * φ ^ 2) / (π + (1 - π) * (1 - φ ^ 2)) ^ 2) π :=
    (hasDerivAt_id' π).div hD hd
  have hmain : HasDerivAt (fun p => nuLimit p φ ν)
      ((0 - (1 * (π + (1 - π) * (1 - φ ^ 2)) - π * φ ^ 2) / (π + (1 - π) * (1 - φ ^ 2)) ^ 2 * φ) *
          (π * ν / (1 - φ)) + (1 - tauTilde π φ * φ) * (1 * ν / (1 - φ))) π :=
    ((hasDerivAt_const π (1 : ℝ)).sub (hτ.mul_const φ)).mul
      (((hasDerivAt_id' π).mul_const ν).div_const (1 - φ))
  refine hmain.congr_deriv ?_
  simp only [nuLimitDeriv, tauTilde]
  field_simp
  ring

/-- **Derivative of the endemic-rate limit, as a value.** Derived here: for $\pi\ge0$ and
$0\le\phi<1$, the
derivative in $\pi$ of $(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ equals `nuLimitDeriv π φ ν`. -/
theorem deriv_nuLimit {π φ ν : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    deriv (fun p => nuLimit p φ ν) π = nuLimitDeriv π φ ν :=
  (hasDerivAt_nuLimit hπ hφ₀ hφ₁).deriv

private theorem nuLimitDeriv_eq {π φ ν : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    nuLimitDeriv π φ ν =
      ν / (1 - φ) * (1 - φ ^ 2) ^ 2 / (π + (1 - π) * (1 - φ ^ 2)) ^ 2 * derivSignPoly π φ := by
  have h2 := (one_sub_sq_pos hφ₀ hφ₁).ne'
  have hd := (denom_pos hπ hφ₀ hφ₁).ne'
  have key : (π + (1 - π) * (1 - φ ^ 2)) ^ 2 - φ * π * (2 * (1 - φ ^ 2) + π * φ ^ 2) =
      (1 - φ ^ 2) ^ 2 * derivSignPoly π φ := by
    rw [derivSignPoly]
    field_simp
    ring
  rw [nuLimitDeriv, one_sub_div (pow_ne_zero 2 hd), key]
  ring

/-- **Sign of the derivative of the endemic-rate limit.** For $\pi\ge0$, $0\le\phi<1$ and
$\nu>0$, the derivative in $\pi$ of $(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ is negative if and only
if

$$(1-\phi)\Bigl(\frac{\pi}{1-\phi^2}\Bigr)^2+(2-2\pi-2\phi+\phi\pi)\frac{\pi}{1-\phi^2}
+(1-\pi)^2<0.$$

Source: Slater and Bebeziqi, JRSS A (2026), Proposition 2 and Appendix A.2, with the direction of
the inequality corrected. -/
theorem deriv_nuLimit_neg_iff {π φ ν : ℝ} (hπ : 0 ≤ π) (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1)
    (hν : 0 < ν) : deriv (fun p => nuLimit p φ ν) π < 0 ↔ derivSignPoly π φ < 0 := by
  have h1 : 0 < 1 - φ := by linarith
  have h2 := one_sub_sq_pos hφ₀ hφ₁
  have hd := denom_pos hπ hφ₀ hφ₁
  have hK : 0 < ν / (1 - φ) * (1 - φ ^ 2) ^ 2 / (π + (1 - π) * (1 - φ ^ 2)) ^ 2 := by positivity
  rw [deriv_nuLimit hπ hφ₀ hφ₁, nuLimitDeriv_eq hπ hφ₀ hφ₁]
  constructor
  · intro h
    by_contra hc
    have := mul_nonneg hK.le (not_lt.mp hc)
    linarith
  · exact mul_neg_of_pos_of_neg hK

private theorem nuLimitDeriv_one (φ ν : ℝ) (hφ₁ : φ < 1) :
    nuLimitDeriv 1 φ ν = (1 - φ - φ ^ 2) * ν := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  rw [nuLimitDeriv]
  field_simp
  ring

/-- **The derivative near complete reporting.** For $0\le\phi<1$, as $\pi\to1$ the derivative in
$\pi$ of $(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ tends to $(1-\phi-\phi^2)\nu$. Derived here: the
source's Section 2 (after Equation (6)) says this derivative is negative for $\pi$ close to $1$,
which holds exactly when $\phi>(\sqrt5-1)/2$ (`one_sub_sub_sq_mul_neg_iff`). -/
theorem tendsto_deriv_nuLimit_one {φ ν : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ < 1) :
    Tendsto (fun π => deriv (fun p => nuLimit p φ ν) π) (𝓝 1) (𝓝 ((1 - φ - φ ^ 2) * ν)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hcont : ContinuousAt (fun π => nuLimitDeriv π φ ν) 1 := by
    have hd1 : (1 + (1 - 1) * (1 - φ ^ 2)) ^ 2 ≠ 0 := by norm_num
    unfold nuLimitDeriv
    fun_prop (disch := assumption)
  have hev : (fun π => nuLimitDeriv π φ ν) =ᶠ[𝓝 1] fun π => deriv (fun p => nuLimit p φ ν) π := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with π hπ
    exact (deriv_nuLimit hπ.le hφ₀ hφ₁).symm
  rw [← nuLimitDeriv_one φ ν hφ₁]
  exact hcont.tendsto.congr' hev

/-- **The derivative at complete reporting is negative exactly for large $\phi$.** Derived here:
for $\phi>0$ and $\nu>0$, $(1-\phi-\phi^2)\nu<0$ if and only if $\phi>(\sqrt5-1)/2$. -/
theorem one_sub_sub_sq_mul_neg_iff {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 < ν) :
    (1 - φ - φ ^ 2) * ν < 0 ↔ (Real.sqrt 5 - 1) / 2 < φ := by
  have h := one_lt_sq_add_mul_iff (π := 1) zero_le_one hφ
  norm_num at h
  rw [mul_neg_iff, ← h]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · linarith
    · linarith
  · intro h1
    exact Or.inr ⟨by linarith, hν⟩

/-- **Below the golden threshold the endemic-rate limit is below $\nu$ and increases in $\pi$.**
Derived here: for $0<\phi<(\sqrt5-1)/2$, $\nu>0$ and every $0<\pi<1$, the value
$(1-\tilde\tau\phi)\pi\nu/(1-\phi)$ is below $\nu$ and its derivative in $\pi$ is positive, so it
falls as $\pi$ decreases. -/
theorem nuLimit_lt_and_deriv_pos {π φ ν : ℝ} (hπ₀ : 0 < π) (hπ₁ : π < 1) (hφ₀ : 0 < φ)
    (hφ : φ < (Real.sqrt 5 - 1) / 2) (hν : 0 < ν) :
    nuLimit π φ ν < ν ∧ 0 < deriv (fun p => nuLimit p φ ν) π := by
  have hs : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφ₁ : φ < 1 := by linarith
  have hgold : φ ^ 2 + φ < 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs0 := Real.sqrt_nonneg 5
    nlinarith [mul_pos (sub_pos.mpr hφ) (by linarith : 0 < (Real.sqrt 5 - 1) / 2 + φ + 1)]
  have hd := denom_pos hπ₀.le hφ₀.le hφ₁
  refine ⟨?_, ?_⟩
  · have h0 := nuLimit_sub (ν := ν) hπ₀.le hφ₀.le hφ₁
    have hneg : (1 - π) * (φ ^ 2 + π * φ - 1) * ν / (π + (1 - π) * (1 - φ ^ 2)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) hν) hd
    linarith
  · rw [deriv_nuLimit hπ₀.le hφ₀.le hφ₁, nuLimitDeriv]
    have h1 : 0 < 1 - φ := by linarith
    have h2 := one_sub_sq_pos hφ₀.le hφ₁
    have hE : φ * π * (2 * (1 - φ ^ 2) + π * φ ^ 2) < (π + (1 - π) * (1 - φ ^ 2)) ^ 2 := by
      rw [denom_eq]
      have hE1 : 0 < (1 - φ) * (1 - φ - φ ^ 2) := mul_pos h1 (by linarith)
      have hid : ((1 - φ ^ 2) + π * φ ^ 2) ^ 2 - φ * π * (2 * (1 - φ ^ 2) + π * φ ^ 2) =
          (1 - φ) * (1 - φ - φ ^ 2) + 2 * (1 - φ ^ 2) * φ * (1 - φ) * (1 - π) +
            φ ^ 3 * (1 - φ) * (1 - π ^ 2) := by
        ring
      have hA : 0 ≤ 2 * (1 - φ ^ 2) * φ * (1 - φ) * (1 - π) := by
        have : 0 ≤ 1 - π := by linarith
        positivity
      have hB : 0 ≤ φ ^ 3 * (1 - φ) * (1 - π ^ 2) := by
        have : 0 ≤ 1 - π ^ 2 := by nlinarith
        positivity
      linarith
    have : 0 < 1 - φ * π * (2 * (1 - φ ^ 2) + π * φ ^ 2) / (π + (1 - π) * (1 - φ ^ 2)) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact hE
    positivity

end Domains.Biology.Epidemiology.UnderReportedPoissonAutoregression
