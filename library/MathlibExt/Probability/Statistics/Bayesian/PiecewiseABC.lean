/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensityProduct
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Piecewise approximate Bayesian computation for discretely observed Markov models

A Markov process with parameter $\theta$ is observed at $n$ times, giving states
$x_1, \dots, x_n$. Leaving out the contribution of $x_1$, the likelihood is the product of the
transition densities $p(x_i \mid x_{i-1}, \theta)$, $2 \le i \le n$ (`markovLikelihood`). The
one-transition posteriors are
$\varphi_i(\theta) = p(x_i \mid x_{i-1}, \theta)\, \pi(\theta) / c_i$ (`transitionPosterior`), where
$\pi$ is the prior density and $c_i$ the normalising integral. Piecewise approximate Bayesian
computation (PW-ABC) estimates each factor $\varphi_i$ separately, multiplies the estimates by
$\pi(\theta)^{2-n}$ and normalises (`pwABCPosterior`).

## Main results

* `exists_markovPosterior_eq`: for $n \ge 1$, if the normalising integrals $c_i$
  ($2 \le i \le n$) of the one-transition posteriors and the normalising integral of the
  posterior are positive, the posterior is a positive constant times
  $\pi(\theta)^{2-n} \prod_{i=2}^n \varphi_i(\theta)$.
* `pwABCPosterior_gaussian`: with a Gaussian prior $\mathcal N(\mu_{pri}, \Sigma_{pri})$ and
  Gaussian factor estimates $\mathcal N(\hat\mu_i, Q_i)$ ($\Sigma_{pri}$ and the $Q_i$ positive
  definite), if $B^{-1} - (n-2)\Sigma_{pri}^{-1}$ is positive definite, where
  $B = (\sum_{i=2}^n Q_i^{-1})^{-1}$ (the inverse of a singular matrix read as $0$, so that
  $B = 0$ and $B^{-1} = 0$ when $n \le 1$) and $a = B \sum_{i=2}^n Q_i^{-1} \hat\mu_i$, the PW-ABC
  estimate with respect to Lebesgue measure is the Gaussian density with precision matrix
  $B^{-1} - (n-2)\Sigma_{pri}^{-1}$ and mean
  $(B^{-1} - (n-2)\Sigma_{pri}^{-1})^{-1} (B^{-1} a - (n-2)\Sigma_{pri}^{-1} \mu_{pri})$.
* `pwABCPosterior_abc_eq_markovPosterior`: for $n \ge 1$, if the normalising integrals of the
  one-transition posteriors built from the per-transition ABC likelihoods are nonzero, PW-ABC with
  those factors is the posterior whose likelihood is the product over the transitions of the
  averages of $p(\cdot \mid x_{i-1}, \theta)$ over the closed balls of radius $\varepsilon$ around
  the $x_i$ (`abcTransition`).

The product rule for the Gaussian factor estimates is
`MetaMathlibExt.prod_multivariateGaussianPDFReal`.

## Implementation notes

Densities are real-valued functions on a measurable space $\Theta$ with a measure $\nu$: the
factorisation and the implied likelihood hold for any measure, not only for Lebesgue measure on
Euclidean space, and the Gaussian statement uses Lebesgue measure. Integrals are Bochner
integrals, read as $0$ for a function that is not integrable, and division by $0$ gives $0$; a
positive (or nonzero) normalising integral is in particular a convergent one. Observations are a
sequence `x : ℕ → X` indexed from $1$; the transitions are $i \in \{2, \dots, n\}$, so the
theorems use only the values of `x` at $1, \dots, n$. The integer power $\pi(\theta)^{2-n}$ is
`zpow`, with $0^k = 0$ for every nonzero integer $k$.

The source also uses kernel density estimates (12) of the factors, with bandwidth matrices (13)
proportional to the sample covariance matrices, and states in (14)–(15) and the display after
(16) that the bias, the variance and the mean integrated squared error of the product of these
estimates are $o(1)$ as the sample size grows with $n$ fixed, under regularity conditions that it
does not list. Those asymptotic statements are not formalised here.

## References

* [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation: fast
  inference for discretely observed Markov models using a factorised posterior distribution*
  (§2, (1)–(4); §2.1, (5)–(9); §2.3, (19)–(21); §2.4, (23)–(26))][white2015piecewise]
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.Bayesian.PiecewiseABC

open MeasureTheory Finset

variable {Θ X : Type*}

/-- **Likelihood of a discretely observed Markov model.** Let $\Theta$ and $\mathcal X$ be sets
(parameters and states), and let $p(y \mid z, \theta)$ be a real number for all states
$y, z \in \mathcal X$ and parameters $\theta \in \Theta$ (in the source, the transition density of
the next observed state $y$ given the current state $z$). For observations $x_1, \dots, x_n$ in
$\mathcal X$ the Markov likelihood of $\theta$ is

$$\pi(x \mid \theta) = \prod_{i=2}^n p(x_i \mid x_{i-1}, \theta),$$

which leaves out the contribution of the first observation $x_1$ and equals $1$ when $n \le 1$.

Source: introduced here, for the likelihood of [S. R. White, T. Kypraios and S. P. Preston,
*Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models
using a factorised posterior distribution* (§2, (1))][white2015piecewise] without its factor
$\pi(x_1 \mid \theta)$, which is defined there for observations of a Markov process at times
$t_1, \dots, t_n$ with transition densities $\pi(x_i \mid x_{i-1}, \theta)$. -/
def markovLikelihood (p : X → X → Θ → ℝ) (x : ℕ → X) (n : ℕ) (θ : Θ) : ℝ :=
  ∏ i ∈ Icc 2 n, p (x i) (x (i - 1)) θ

/-- **One-transition posterior of a Markov model.** Let $\nu$ be a measure on a measurable space
$\Theta$, let $\pi : \Theta \to \mathbb{R}$ (in the source, a prior density), let
$p(y \mid z, \theta)$ be a real number for all states $y, z$ of a set $\mathcal X$ and all
$\theta \in \Theta$ (in the source, a transition density), and let $x_0, x_1, \dots$ be states.
For an index $i$, with $i - 1$ read as $0$ when $i = 0$, the one-transition posterior of the
transition from $x_{i-1}$ to $x_i$ is

$$\varphi_i(\theta) = \frac{p(x_i \mid x_{i-1}, \theta)\, \pi(\theta)}{c_i}, \qquad
c_i = \int p(x_i \mid x_{i-1}, \vartheta)\, \pi(\vartheta)\, d\nu(\vartheta),$$

where the integral of a function that is not integrable is read as $0$ and division by $0$
gives $0$.

Source: introduced here, for the densities $\varphi_i$, $2 \le i \le n$, of [S. R. White,
T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation: fast inference for
discretely observed Markov models using a factorised posterior distribution* (§2, the display
after (2))][white2015piecewise], which are defined there for a prior density and the transition
densities of observations $x_1, \dots, x_n$ of a Markov process. -/
noncomputable def transitionPosterior [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) (i : ℕ) (θ : Θ) : ℝ :=
  p (x i) (x (i - 1)) θ * prior θ / ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν

/-- **Posterior of a discretely observed Markov model.** Let $\nu$ be a measure on a measurable
space $\Theta$, let $\pi : \Theta \to \mathbb{R}$ (in the source, a prior density), let
$p(y \mid z, \theta)$ be a real number for all states $y, z$ of a set $\mathcal X$ and all
$\theta \in \Theta$ (in the source, a transition density), and let $x_1, \dots, x_n$ be
observations. With the Markov likelihood
$\pi(x \mid \theta) = \prod_{i=2}^n p(x_i \mid x_{i-1}, \theta)$, the posterior is

$$\pi(\theta \mid x) = \frac{\pi(x \mid \theta)\, \pi(\theta)}
{\int \pi(x \mid \vartheta)\, \pi(\vartheta)\, d\nu(\vartheta)},$$

where the integral of a function that is not integrable is read as $0$ and division by $0$
gives $0$.

Source: introduced here, for the posterior density of [S. R. White, T. Kypraios and S. P. Preston,
*Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models
using a factorised posterior distribution* (§2, (2))][white2015piecewise], which is defined there
for a prior density and the transition densities of a Markov process, the factor of the first
observation being left out. -/
noncomputable def markovPosterior [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) (n : ℕ) (θ : Θ) : ℝ :=
  markovLikelihood p x n θ * prior θ / ∫ ϑ, markovLikelihood p x n ϑ * prior ϑ ∂ν

/-- **Piecewise ABC posterior estimate.** Let $\nu$ be a measure on a measurable space $\Theta$,
let $\pi : \Theta \to \mathbb{R}$ (in the source, a prior density), let $n \in \mathbb{N}$ and for
$2 \le i \le n$ let $f_i : \Theta \to \mathbb{R}$ (in the source, estimates of the factor
densities). The piecewise ABC estimate is the normalised function

$$\hat\pi(\theta) = \frac{g(\theta)}{\int g(\vartheta)\, d\nu(\vartheta)}, \qquad
g(\theta) = \pi(\theta)^{2-n} \prod_{i=2}^n f_i(\theta),$$

where $\pi(\theta)^{2-n}$ is an integer power, with $0^k = 0$ for every nonzero integer $k$ and
$0^0 = 1$, the integral of a function that is not integrable is read as $0$, and division by $0$
gives $0$.

Source: introduced here, for the estimate of [S. R. White, T. Kypraios and S. P. Preston,
*Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models
using a factorised posterior distribution* (§2, (3)–(4))][white2015piecewise], which is defined
there for a prior density and density estimates of the factors $\varphi_i$ built from samples. -/
noncomputable def pwABCPosterior [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (f : ℕ → Θ → ℝ) (n : ℕ) (θ : Θ) : ℝ :=
  prior θ ^ ((2 : ℤ) - n) * (∏ i ∈ Icc 2 n, f i θ) /
    ∫ ϑ, prior ϑ ^ ((2 : ℤ) - n) * ∏ i ∈ Icc 2 n, f i ϑ ∂ν

/-- **Per-transition ABC likelihood.** Let $\mathcal X$ be a pseudometric space with a measure
$\mu$ on its measurable structure, let $\varepsilon \in \mathbb{R}$, and let
$p(y \mid z, \theta)$ be a real number for all states $y, z \in \mathcal X$ and all parameters
$\theta$ of a set $\Theta$ (in the source, a transition density). For states $y, z$ and a
parameter $\theta$, the ABC likelihood of $y$ given $z$ is the average of
$p(\cdot \mid z, \theta)$ over the closed ball $\bar B(y, \varepsilon)$ of radius $\varepsilon$
around $y$,

$$\tilde p_\varepsilon(y \mid z, \theta) = \frac{1}{\mu(\bar B(y, \varepsilon))}
\int_{\bar B(y, \varepsilon)} p(y' \mid z, \theta)\, d\mu(y'),$$

read as $0$ when the ball has measure $0$ or infinite measure, or when $p(\cdot \mid z, \theta)$
is not integrable on it.

Source: introduced here, for the per-transition ABC approximation
$\tilde\pi_{\mathrm{ABC}}(x_i \mid x_{i-1}, \theta)$ of [S. R. White, T. Kypraios and
S. P. Preston, *Piecewise Approximate Bayesian Computation: fast inference for discretely observed
Markov models using a factorised posterior distribution* (§2.4, the kernel $K_{\varepsilon,p}$
described after (24), (25) and the display before (26))][white2015piecewise], which is defined
there for continuous or discrete data with an $L^p$ norm as the average of the transition density
over the $L^p$ ball of radius $\varepsilon$ around the observed state. -/
noncomputable def abcTransition [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (ε : ℝ) (p : X → X → Θ → ℝ) (y z : X) (θ : Θ) : ℝ :=
  ⨍ y' in Metric.closedBall y ε, p y' z θ ∂μ

-- The factorisation without normalisation: for `n ≥ 1` and nonzero normalising integrals
-- `c i = ∫ p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν` (`2 ≤ i ≤ n`), the likelihood times the prior is
-- `(∏ c i) * prior θ ^ (2 - n) * ∏ φᵢ θ`.
theorem markovLikelihood_mul_eq [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν ≠ 0) (θ : Θ) :
    markovLikelihood p x n θ * prior θ =
      (∏ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν) *
        (prior θ ^ ((2 : ℤ) - n) * ∏ i ∈ Icc 2 n, transitionPosterior ν prior p x i θ) := by
  set C := ∏ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν with hCdef
  have hC : C ≠ 0 := prod_ne_zero_iff.mpr hc
  have hcard : (Icc 2 n).card = n - 1 := by rw [Nat.card_Icc]; omega
  have hprod : ∏ i ∈ Icc 2 n, transitionPosterior ν prior p x i θ =
      markovLikelihood p x n θ * prior θ ^ (n - 1) / C := by
    simp only [transitionPosterior, markovLikelihood, prod_div_distrib, prod_mul_distrib,
      prod_const, hcard, hCdef]
  rw [hprod]
  by_cases hπ : prior θ = 0
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp [hπ]
    · simp [hπ, zero_pow (show n - 1 ≠ 0 by omega)]
  · have hexp : prior θ ^ ((2 : ℤ) - n) * prior θ ^ (n - 1) = prior θ := by
      rw [← zpow_natCast, ← zpow_add₀ hπ, Nat.cast_sub hn]
      norm_num
    rw [mul_div_assoc', mul_left_comm, mul_div_assoc, ← mul_assoc, hexp]
    field_simp

/-- **Factorisation of the posterior of a discretely observed Markov model.** Let $\nu$ be a
measure on a measurable space $\Theta$, let $\pi : \Theta \to \mathbb{R}$ (in the source, a prior
density), let $p(y \mid z, \theta)$ be a real number for all states $y, z$ of a set $\mathcal X$ and
all $\theta \in \Theta$ (in the source, a transition density), and let $x_1, \dots, x_n$ be
observations with $n \ge 1$. Let $\pi(x \mid \theta) = \prod_{i=2}^n p(x_i \mid x_{i-1}, \theta)$
be the Markov likelihood, which leaves out the first observation, and
$\pi(\theta \mid x) = \pi(x \mid \theta)\, \pi(\theta) / Z$ the posterior, where
$Z = \int \pi(x \mid \vartheta)\, \pi(\vartheta)\, d\nu(\vartheta)$. For $2 \le i \le n$ let
$\varphi_i(\theta) = p(x_i \mid x_{i-1}, \theta)\, \pi(\theta) / c_i$ be the one-transition
posteriors, where $c_i = \int p(x_i \mid x_{i-1}, \vartheta)\, \pi(\vartheta)\, d\nu(\vartheta)$.
The integral of a function that is not integrable is read as $0$, so that a positive integral
converges. Suppose that $Z > 0$ and that $c_i > 0$ for $2 \le i \le n$ (these conditions say that
the posteriors $\varphi_i$ and $\pi(\theta \mid x)$ are normalised by positive finite numbers, and
$n \ge 1$ says that the first observation $x_1$ exists). Then there is a constant $C > 0$ such that
for every $\theta \in \Theta$

$$\pi(\theta \mid x) = C\, \pi(\theta)^{2-n} \prod_{i=2}^n \varphi_i(\theta),$$

where $\pi(\theta)^{2-n}$ is an integer power, with $0^k = 0$ for every nonzero integer $k$.

Source: [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation:
fast inference for discretely observed Markov models using a factorised posterior distribution*
(§2, (2))][white2015piecewise], which states it for a prior density and the transition densities of
a Markov process with parameter vector $\theta$. -/
theorem exists_markovPosterior_eq [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ i ∈ Icc 2 n, 0 < ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν)
    (hZ : 0 < ∫ ϑ, markovLikelihood p x n ϑ * prior ϑ ∂ν) :
    ∃ C > 0, ∀ θ, markovPosterior ν prior p x n θ =
      C * (prior θ ^ ((2 : ℤ) - n) * ∏ i ∈ Icc 2 n, transitionPosterior ν prior p x i θ) := by
  refine ⟨(∏ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν) /
    ∫ ϑ, markovLikelihood p x n ϑ * prior ϑ ∂ν, div_pos (prod_pos hc) hZ, fun θ => ?_⟩
  rw [markovPosterior, markovLikelihood_mul_eq ν prior p x hn (fun i hi => (hc i hi).ne') θ]
  ring

-- Normalising `prior θ ^ (2 - n) * ∏ φᵢ θ` gives back the posterior: PW-ABC with the exact
-- one-transition posteriors as factors is exact (for `n ≥ 1` and nonzero normalising integrals).
theorem pwABCPosterior_transitionPosterior [MeasurableSpace Θ] (ν : Measure Θ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν ≠ 0) (θ : Θ) :
    pwABCPosterior ν prior (transitionPosterior ν prior p x) n θ =
      markovPosterior ν prior p x n θ := by
  set C := ∏ i ∈ Icc 2 n, ∫ ϑ, p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν with hCdef
  have hC : C ≠ 0 := prod_ne_zero_iff.mpr hc
  have h : ∀ θ, prior θ ^ ((2 : ℤ) - n) * ∏ i ∈ Icc 2 n, transitionPosterior ν prior p x i θ =
      C⁻¹ * (markovLikelihood p x n θ * prior θ) := fun θ => by
    rw [markovLikelihood_mul_eq ν prior p x hn hc θ, ← hCdef, inv_mul_cancel_left₀ hC]
  rw [pwABCPosterior, markovPosterior]
  simp_rw [h]
  rw [integral_const_mul, mul_div_mul_left _ _ (inv_ne_zero hC)]

/-- **The implied likelihood of piecewise ABC.** Let $\nu$ be a measure on a measurable space
$\Theta$, let $\pi : \Theta \to \mathbb{R}$ (in the source, a prior density), let $\mathcal X$ be a
pseudometric space with a measure $\mu$ on its measurable structure, let
$\varepsilon \in \mathbb{R}$, let $p(y \mid z, \theta)$ be a real number for all states
$y, z \in \mathcal X$ and all $\theta \in \Theta$ (in the source, a transition density), and let
$x_1, \dots, x_n$ be observations with $n \ge 1$. Let

$$\tilde p_\varepsilon(y \mid z, \theta) = \frac{1}{\mu(\bar B(y, \varepsilon))}
\int_{\bar B(y, \varepsilon)} p(y' \mid z, \theta)\, d\mu(y')$$

be the average of $p(\cdot \mid z, \theta)$ over the closed ball $\bar B(y, \varepsilon)$ of radius
$\varepsilon$ around $y$ (read as $0$ when the ball has measure $0$ or infinite measure, or when
the function is not integrable on it). For $2 \le i \le n$ let
$\varphi^\varepsilon_i(\theta) =
\tilde p_\varepsilon(x_i \mid x_{i-1}, \theta)\, \pi(\theta) / c_i$, where
$c_i = \int \tilde p_\varepsilon(x_i \mid x_{i-1}, \vartheta)\, \pi(\vartheta)\,
d\nu(\vartheta)$, and suppose that $c_i \ne 0$ for $2 \le i \le n$ (the normalisation that
defines $\varphi^\varepsilon_i$; no sign condition on $\pi$ or $p$ is assumed, and $n \ge 1$ says
that the first observation $x_1$ exists). Then normalising
$\pi(\theta)^{2-n} \prod_{i=2}^n \varphi^\varepsilon_i(\theta)$ gives the posterior whose likelihood
is the product of the ball averages: for every $\theta \in \Theta$

$$\frac{\pi(\theta)^{2-n} \prod_{i=2}^n \varphi^\varepsilon_i(\theta)}
{\int \pi(\vartheta)^{2-n} \prod_{i=2}^n \varphi^\varepsilon_i(\vartheta)\, d\nu(\vartheta)} =
\frac{\prod_{i=2}^n \tilde p_\varepsilon(x_i \mid x_{i-1}, \theta)\, \pi(\theta)}
{\int \prod_{i=2}^n \tilde p_\varepsilon(x_i \mid x_{i-1}, \vartheta)\, \pi(\vartheta)\,
d\nu(\vartheta)},$$

where $\pi(\theta)^{2-n}$ is an integer power, with $0^k = 0$ for every nonzero integer $k$, the
integral of a function that is not integrable is read as $0$, and division by $0$ gives $0$.

Source: [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation:
fast inference for discretely observed Markov models using a factorised posterior distribution*
(§2.4, (23) and (26))][white2015piecewise], which states, for $L^p$ balls in the data space, that
the likelihood implied by PW-ABC is the product (26) of the per-transition ABC likelihoods; the
source does not prove it, and the proof is derived here. -/
theorem pwABCPosterior_abc_eq_markovPosterior [MeasurableSpace Θ] [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure Θ) (μ : Measure X) (ε : ℝ) (prior : Θ → ℝ)
    (p : X → X → Θ → ℝ) (x : ℕ → X) {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ i ∈ Icc 2 n, ∫ ϑ, abcTransition μ ε p (x i) (x (i - 1)) ϑ * prior ϑ ∂ν ≠ 0)
    (θ : Θ) :
    pwABCPosterior ν prior (transitionPosterior ν prior (abcTransition μ ε p) x) n θ =
      markovPosterior ν prior (abcTransition μ ε p) x n θ :=
  pwABCPosterior_transitionPosterior ν prior (abcTransition μ ε p) x hn hc θ

open MetaMathlibExt Matrix WithLp in
/-- **Gaussian piecewise ABC posterior.** Let $\iota$ be a finite set of size $d$ and let
$n \in \mathbb{N}$. For $\mu, \theta \in \mathbb{R}^\iota$ and a positive definite real
$\iota \times \iota$ matrix $S$, write $\mathcal N(\theta \mid \mu, S) = (2\pi)^{-d/2}
(\det S)^{-1/2} \exp\big(-\tfrac12 (\theta - \mu)^\top S^{-1} (\theta - \mu)\big)$, the density of
the multivariate Gaussian law with mean $\mu$ and covariance matrix $S$. Let
$\mu_{pri} \in \mathbb{R}^\iota$ and let $\Sigma_{pri}$ be a positive definite real
$\iota \times \iota$ matrix, and for $2 \le i \le n$ let $\hat\mu_i \in \mathbb{R}^\iota$ and let
$Q_i$ be a positive definite real $\iota \times \iota$ matrix. Let $B$ be the inverse of
$\sum_{i=2}^n Q_i^{-1}$ (the inverse of a singular matrix being read as $0$, so that $B = 0$ and
$B^{-1} = 0$ when $n \le 1$), let $a = B \sum_{i=2}^n Q_i^{-1} \hat\mu_i$, and suppose that
$P = B^{-1} - (n-2) \Sigma_{pri}^{-1}$ is positive definite. Let $\hat\pi$ be the piecewise ABC
estimate $\hat\pi(\theta) = g(\theta) / \int g(\vartheta)\, d\vartheta$ with respect to Lebesgue
measure, where $g(\theta) = \mathcal N(\theta \mid \mu_{pri}, \Sigma_{pri})^{2-n} \prod_{i=2}^n
\mathcal N(\theta \mid \hat\mu_i, Q_i)$ for the Gaussian prior density and the Gaussian estimates
of the factors. Then $\hat\pi$ is the Gaussian density with precision matrix $P$ and mean
$P^{-1}(B^{-1} a - (n-2) \Sigma_{pri}^{-1} \mu_{pri})$: for every $\theta \in \mathbb{R}^\iota$

$$\hat\pi(\theta) = \mathcal N\big(\theta \mid P^{-1}(B^{-1} a - (n-2) \Sigma_{pri}^{-1}
\mu_{pri}), P^{-1}\big).$$

Source: [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation:
fast inference for discretely observed Markov models using a factorised posterior distribution*
(§2.3, (19)–(21))][white2015piecewise], which states it for a Gaussian prior and the Gaussian
approximations (6) of the factor densities, whose means and covariance matrices are the sample
means and sample covariance matrices of the ABC samples, with no positive definiteness condition
on $P$; that condition is taken from the ATLAS roadmap page *Piecewise ABC factorisation of the
posterior of a discretely observed Markov model*. The source does not prove the statement, and
the proof is derived here. -/
theorem pwABCPosterior_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (μpri : EuclideanSpace ℝ ι) {Spri : Matrix ι ι ℝ} (hpri : Spri.PosDef)
    (m : ℕ → EuclideanSpace ℝ ι) {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ i ∈ Icc 2 n, (Q i).PosDef)
    {B : Matrix ι ι ℝ} (hB : B = (∑ i ∈ Icc 2 n, (Q i)⁻¹)⁻¹)
    {a : ι → ℝ} (ha : a = B *ᵥ ∑ i ∈ Icc 2 n, (Q i)⁻¹ *ᵥ ofLp (m i))
    (hP : (B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹).PosDef) (θ : EuclideanSpace ℝ ι) :
    pwABCPosterior volume (multivariateGaussianPDFReal μpri Spri)
        (fun i => multivariateGaussianPDFReal (m i) (Q i)) n θ =
      multivariateGaussianPDFReal
        (toLp 2 ((B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹)⁻¹ *ᵥ
          (B⁻¹ *ᵥ a - ((n : ℝ) - 2) • (Spri⁻¹ *ᵥ ofLp μpri))))
        (B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹)⁻¹ θ := by
  classical
  -- `B⁻¹ = ∑ Qᵢ⁻¹` and `B⁻¹ a = ∑ Qᵢ⁻¹ μ̂ᵢ`, also when the sum is empty
  have hBinv : B⁻¹ = ∑ i ∈ Icc 2 n, (Q i)⁻¹ ∧
      B⁻¹ *ᵥ a = ∑ i ∈ Icc 2 n, (Q i)⁻¹ *ᵥ ofLp (m i) := by
    rcases (Icc 2 n).eq_empty_or_nonempty with h | h
    · simp [hB, ha, h]
    · have hpd := posDef_sum h fun i hi => (hQ i hi).inv
      have hu : IsUnit (∑ i ∈ Icc 2 n, (Q i)⁻¹).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
      have hBpd : B.PosDef := by rw [hB]; exact hpd.inv
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBpd.det_pos.ne'
      refine ⟨by rw [hB, nonsing_inv_nonsing_inv _ hu], ?_⟩
      rw [ha, mulVec_mulVec, nonsing_inv_mul _ hBu, one_mulVec]
  -- the prior and the factors as one family of powers of Gaussian densities, indexed by
  -- `insert 0 (Icc 2 n)`, the prior at `0` with exponent `2 - n`
  set s := insert 0 (Icc 2 n) with hs
  have h0 : (0 : ℕ) ∉ Icc 2 n := by simp
  set μ' : ℕ → EuclideanSpace ℝ ι := fun j => if j = 0 then μpri else m j with hμ'
  set S' : ℕ → Matrix ι ι ℝ := fun j => if j = 0 then Spri else Q j with hS'
  set c : ℕ → ℝ := fun j => if j = 0 then 2 - n else 1 with hc
  have hS's : ∀ j ∈ s, (S' j).PosDef := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa [hS'] using hpri
    · have : j ≠ 0 := by rintro rfl; exact h0 hj
      simpa [hS', this] using hQ j hj
  have hsum : ∑ j ∈ s, c j • (S' j)⁻¹ = B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹ := by
    rw [hs, sum_insert h0, hBinv.1]
    have : ∑ j ∈ Icc 2 n, c j • (S' j)⁻¹ = ∑ i ∈ Icc 2 n, (Q i)⁻¹ :=
      sum_congr rfl fun j hj => by
        have : j ≠ 0 := by rintro rfl; exact h0 hj
        simp [hc, hS', this]
    rw [this]
    simp only [hc, hS', ↓reduceIte]
    rw [show (2 : ℝ) - n = -((n : ℝ) - 2) by ring, neg_smul]
    abel
  have hmean : ∑ j ∈ s, c j • ((S' j)⁻¹ *ᵥ ofLp (μ' j)) =
      B⁻¹ *ᵥ a - ((n : ℝ) - 2) • (Spri⁻¹ *ᵥ ofLp μpri) := by
    rw [hs, sum_insert h0, hBinv.2]
    have : ∑ j ∈ Icc 2 n, c j • ((S' j)⁻¹ *ᵥ ofLp (μ' j)) =
        ∑ i ∈ Icc 2 n, (Q i)⁻¹ *ᵥ ofLp (m i) :=
      sum_congr rfl fun j hj => by
        have : j ≠ 0 := by rintro rfl; exact h0 hj
        simp [hc, hS', hμ', this]
    rw [this]
    simp only [hc, hS', hμ', ↓reduceIte]
    rw [show (2 : ℝ) - n = -((n : ℝ) - 2) by ring, neg_smul]
    abel
  have hPs : (∑ j ∈ s, c j • (S' j)⁻¹).PosDef := hsum ▸ hP
  obtain ⟨w, hw, hprod⟩ := prod_rpow_multivariateGaussianPDFReal hS's c hPs
  rw [hsum, hmean] at hprod
  -- the numerator of the estimate is `w` times the Gaussian density
  have hg : ∀ θ, multivariateGaussianPDFReal μpri Spri θ ^ ((2 : ℤ) - n) *
      ∏ i ∈ Icc 2 n, multivariateGaussianPDFReal (m i) (Q i) θ =
      w * multivariateGaussianPDFReal
        (toLp 2 ((B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹)⁻¹ *ᵥ
          (B⁻¹ *ᵥ a - ((n : ℝ) - 2) • (Spri⁻¹ *ᵥ ofLp μpri))))
        (B⁻¹ - ((n : ℝ) - 2) • Spri⁻¹)⁻¹ θ := fun θ => by
    rw [← hprod θ, hs, prod_insert h0]
    congr 1
    · simp only [hμ', hS', hc, ↓reduceIte]
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    · refine prod_congr rfl fun j hj => ?_
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      simp [hμ', hS', hc, this]
  rw [pwABCPosterior]
  simp_rw [hg]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal _ hP.inv, mul_one,
    mul_div_cancel_left₀ _ hw.ne']

end MathlibExt.Probability.Statistics.Bayesian.PiecewiseABC
