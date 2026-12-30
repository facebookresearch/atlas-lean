/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import MathlibExt.Analysis.Calculus.DotProductGradient
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.ContinuousDistributions

/-!
# A lower bound on the variance of likelihood-ratio gradients with noisy steps

A robot chooses an action every $\delta$ seconds in a world with noisy dynamics. How small can the
variance of its policy-gradient estimate be when it acts often, whatever the constant baseline? The
robot here is a controlled integrator with $n \ge 1$ steps of length $\delta = 1/n$: $x_0 = 0$ and
$x_{k+1} = x_k + \delta u_k + s \sqrt{\delta}\, \xi_k$, with actions
$u_k = \theta + \sigma \varepsilon_k$ and $2n$ independent standard Gaussian noises $\varepsilon_k$
and $\xi_k$. The payoff of a run is $f(x_n)$, and the estimates are those of the derivative of its
mean with respect to $\theta$.

* `IsStepNoise`: the $2n$ noises are independent and standard Gaussian.
* `action`, `outcome`: the actions $u_k$ and the outcome $x_n$.
* `likelihoodRatioEstimate`: the estimate $(f(x_n) - b) \sum_k (u_k - \theta)/\sigma^2$ with a
  constant baseline $b$.
* `pathwiseEstimate`: the estimate $f'(x_n)$.
* `outcome_hasLaw`: $x_n$ has the Gaussian law with mean $\theta$ and variance $\sigma^2/n + s^2$.
* `likelihood_ratio_variance_ge`: for $\sigma \ne 0$, every measurable payoff and every constant
  baseline $b$, the variance of the likelihood-ratio estimate is at least
  $n^2 s^2/(\sigma^2(\sigma^2 + n s^2))$ times the mean of $(f(x_n) - b)^2$.
* `pathwise_estimate`: for a differentiable payoff with $|f'| \le M$, the pathwise estimate has as
  mean the derivative of the mean payoff, and a variance at most $M^2$.
* `linear_payoff`: for $\sigma \ne 0$ and $f(x) = x$ the likelihood-ratio estimate has mean $1$ and
  variance $n(s^2 + (\theta - b)^2)/\sigma^2 + 2$.

**Reading.** Let $\sigma \ne 0$. With noise in the dynamics ($s \ne 0$), the factor
$n^2 s^2/(\sigma^2(\sigma^2 + n s^2))$ is about $n/\sigma^2$ for large $n$, and at least
$n/(2\sigma^2)$ once $n s^2 \ge \sigma^2$. For every measurable payoff and every constant baseline,
the variance of the likelihood-ratio estimate is at least this factor times the mean squared
distance of the payoff from the baseline. This distance also depends on $n$, and it is $0$ for a
payoff equal to the baseline, so the bound at each $n$ does not say that the variance grows with
$n$. It does grow for $f(x) = x$ and $s \ne 0$, where it is at least $n s^2/\sigma^2 + 2$ for every
constant baseline. The pathwise estimate of a payoff with $|f'| \le M$ has a variance at most $M^2$
for every $n$. For $s = 0$ the factor is $0$, and then, for $f(x) = x$, the baseline $b = \theta$
gives the variance $2$ for every $n$.

## References

* R. Munos, *Policy gradient in continuous time*, Journal of Machine Learning Research 7 (2006).
* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
  learning*, Machine Learning 8 (1992).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.NoisyStepsGradient

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- **Independent standard Gaussian noises of $n$ steps.** For a measure $P$ and $n \in \mathbb{N}$,
the action noises $\varepsilon_0, \dots, \varepsilon_{n-1}$ and the step noises
$\xi_0, \dots, \xi_{n-1}$, real functions on the underlying space, are $2n$ independent random
variables under $P$, each with the standard Gaussian law.

Source: introduced here as notation. -/
structure IsStepNoise (P : Measure Ω) (n : ℕ) (ε ξ : Fin n → Ω → ℝ) : Prop where
  /-- The $2n$ noises are independent under $P$.

  Source: introduced here as notation. -/
  indep : iIndepFun (Sum.elim ε ξ) P
  /-- Each action noise has the standard Gaussian law under $P$.

  Source: introduced here as notation. -/
  hasLaw_action : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P
  /-- Each step noise has the standard Gaussian law under $P$.

  Source: introduced here as notation. -/
  hasLaw_step : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P

/-- **Action of step $k$.** For reals $\theta$ and $\sigma$, action noises
$\varepsilon_0, \dots, \varepsilon_{n-1}$ and a step $k < n$, the action is
$u_k = \theta + \sigma \varepsilon_k$.

Source: introduced here as notation. -/
def action (θ σ : ℝ) (ε : Fin n → Ω → ℝ) (k : Fin n) (ω : Ω) : ℝ := θ + σ * ε k ω

/-- **Outcome of $n$ noisy steps.** For $n \in \mathbb{N}$, reals $\theta$, $\sigma$ and $s$, and
noises $\varepsilon_k$ and $\xi_k$ for $k < n$, let $u_k = \theta + \sigma \varepsilon_k$. The
outcome is $x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$: the state after $n$ steps of
$x_{k+1} = x_k + \delta u_k + s \sqrt{\delta}\, \xi_k$ from $x_0 = 0$, with $\delta = 1/n$. For
$n = 0$ the sum is empty and the outcome is $0$.

Source: introduced here as notation: the Euler scheme with time step $1/n$ for the controlled
diffusion $dx = u\, dt + s\, dW$ up to the time $1$. For $s = 0$ the dynamics are deterministic,
as in the continuous-time setting of R. Munos, *Policy gradient in continuous time*, Journal of
Machine Learning Research 7 (2006). -/
noncomputable def outcome (θ σ s : ℝ) (ε ξ : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k, (action θ σ ε k ω / n + s / √n * ξ k ω)

/-- **Likelihood-ratio estimate with a constant baseline.** For a payoff
$f : \mathbb{R} \to \mathbb{R}$, a constant baseline $b$, reals $\theta$, $\sigma$ and $s$, and
noises $\varepsilon_k$ and $\xi_k$ for $k < n$, with the actions
$u_k = \theta + \sigma \varepsilon_k$ and the outcome
$x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$, the estimate is
$(f(x_n) - b) \sum_{k < n} (u_k - \theta)/\sigma^2$. For $\sigma = 0$ the estimate is $0$, a
division by $0$ giving $0$.

Source: the likelihood-ratio estimate with a baseline of R. J. Williams, *Simple statistical
gradient-following algorithms for connectionist reinforcement learning*, Machine Learning 8
(1992), for Gaussian actions; written here for the outcome of $n$ steps. -/
noncomputable def likelihoodRatioEstimate (f : ℝ → ℝ) (b θ σ s : ℝ) (ε ξ : Fin n → Ω → ℝ)
    (ω : Ω) : ℝ :=
  (f (outcome θ σ s ε ξ ω) - b) * ∑ k, (action θ σ ε k ω - θ) / σ ^ 2

/-- **Pathwise estimate.** For a payoff $f : \mathbb{R} \to \mathbb{R}$, reals $\theta$, $\sigma$
and $s$, and noises $\varepsilon_k$ and $\xi_k$ for $k < n$, with the outcome
$x_n = \sum_{k < n} ((\theta + \sigma \varepsilon_k)/n + (s/\sqrt{n})\, \xi_k)$, the estimate is
$f'(x_n)$, the derivative of $f$ at $x_n$, which is $0$ where $f$ is not differentiable.

Source: the pathwise estimate of the gradient in R. Munos, *Policy gradient in continuous time*,
Journal of Machine Learning Research 7 (2006); written here for the outcome of $n$ steps. -/
noncomputable def pathwiseEstimate (f : ℝ → ℝ) (θ σ s : ℝ) (ε ξ : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  deriv f (outcome θ σ s ε ξ ω)

/-! ### Linear combinations of the noises -/

-- The noises as one family indexed by `Fin n ⊕ Fin n`.
private abbrev noise (ε ξ : Fin n → Ω → ℝ) : Fin n ⊕ Fin n → Ω → ℝ := Sum.elim ε ξ

-- A linear combination of the noises.
private noncomputable def lin (ε ξ : Fin n → Ω → ℝ) (c : Fin n ⊕ Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ i, c i * noise ε ξ i ω

-- Each noise has the standard Gaussian law.
private lemma hasLaw_noise {ε ξ : Fin n → Ω → ℝ} (hP : IsStepNoise P n ε ξ) (i : Fin n ⊕ Fin n) :
    HasLaw (noise ε ξ i) (gaussianReal 0 1) P := by
  cases i with
  | inl k => exact hP.hasLaw_action k
  | inr k => exact hP.hasLaw_step k

-- Each noise is square integrable.
private lemma memLp_noise {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (i : Fin n ⊕ Fin n) (p : ℝ≥0) : MemLp (noise ε ξ i) p P := by
  have h := hasLaw_noise hP i
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) p)
  rw [← h.map_eq] at this
  exact (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).1 this

-- A linear combination of the noises is square integrable.
private lemma memLp_lin {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c : Fin n ⊕ Fin n → ℝ) (p : ℝ≥0) : MemLp (lin ε ξ c) p P :=
  memLp_finsetSum _ fun i _ => (memLp_noise hP i p).const_mul (c i)

-- A linear combination of the noises has mean zero.
private lemma integral_lin [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c : Fin n ⊕ Fin n → ℝ) : ∫ ω, lin ε ξ c ω ∂P = 0 := by
  unfold lin
  rw [integral_finsetSum _ fun i _ => ((memLp_noise hP i 1).integrable le_rfl).const_mul (c i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, (hasLaw_noise hP i).integral_eq, integral_id_gaussianReal, mul_zero]

-- Covariances of the noises.
private lemma covariance_noise {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (i j : Fin n ⊕ Fin n) :
    cov[noise ε ξ i, noise ε ξ j; P] = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (hasLaw_noise hP i).aemeasurable, (hasLaw_noise hP i).variance_eq,
      variance_id_gaussianReal]
    rfl
  · exact (hP.indep.indepFun h).covariance_eq_zero (memLp_noise hP i 2) (memLp_noise hP j 2)

-- Covariance of two linear combinations.
private lemma covariance_lin [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c d : Fin n ⊕ Fin n → ℝ) :
    cov[lin ε ξ c, lin ε ξ d; P] = ∑ i, c i * d i := by
  unfold lin
  rw [covariance_fun_sum_fun_sum (fun i => (memLp_noise hP i 2).const_mul (c i))
    (fun i => (memLp_noise hP i 2).const_mul (d i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_noise hP]
  simp [Finset.sum_ite_eq]

-- Two linear combinations are jointly Gaussian.
private lemma hasGaussianLaw_pair {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c d : Fin n ⊕ Fin n → ℝ) :
    HasGaussianLaw (fun ω => (lin ε ξ c ω, lin ε ξ d ω)) P := by
  have hV := hP.indep.hasGaussianLaw fun i => (hasLaw_noise hP i).hasGaussianLaw
  have h := hV.map ((Real.dotL c).prod (Real.dotL d))
  convert h using 1
  funext ω
  simp [lin, dotProduct, mul_comm]

-- Uncorrelated linear combinations are independent.
private lemma indepFun_lin [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) {c d : Fin n ⊕ Fin n → ℝ} (h : ∑ i, c i * d i = 0) :
    IndepFun (lin ε ξ c) (lin ε ξ d) P :=
  (hasGaussianLaw_pair hP c d).indepFun_of_covariance_eq_zero (by rw [covariance_lin hP, h])

-- The law of a linear combination.
private lemma map_lin [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c : Fin n ⊕ Fin n → ℝ) :
    P.map (lin ε ξ c) = gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  rw [(hasGaussianLaw_pair hP c c).fst.map_eq_gaussianReal, integral_lin hP,
    ← covariance_self (hasGaussianLaw_pair hP c c).fst.aemeasurable, covariance_lin hP]
  simp_rw [sq]

/-! ### Gaussian integrals -/

-- The second moment of a centred Gaussian law is its variance.
private lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ w, w ^ 2 ∂gaussianReal 0 v = v := by
  simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 v

-- The mean square of an affine function of a centred Gaussian variable of variance `v` is at
-- least the square of the slope times `v`.
private lemma ofReal_le_lintegral_sq (p q : ℝ) (v : ℝ≥0) :
    ENNReal.ofReal (q ^ 2 * v) ≤ ∫⁻ w, ENNReal.ofReal ((p + q * w) ^ 2) ∂gaussianReal 0 v := by
  have hL : MemLp (fun w : ℝ => p + q * w) 2 (gaussianReal 0 v) :=
    (memLp_const p).add ((memLp_id_gaussianReal 2).const_mul q)
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Integrable (fun w : ℝ => w) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun w : ℝ => w ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hexp : (fun w : ℝ => (p + q * w) ^ 2) =
      fun w => (p ^ 2 + 2 * p * q * w) + q ^ 2 * w ^ 2 := by
    funext w; ring
  rw [hexp, integral_add (f := fun w : ℝ => p ^ 2 + 2 * p * q * w)
    (g := fun w : ℝ => q ^ 2 * w ^ 2) ((integrable_const _).add (h1.const_mul _))
    (h2.const_mul _), integral_add (f := fun _ : ℝ => p ^ 2) (g := fun w : ℝ => 2 * p * q * w)
    (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, integral_id_gaussianReal, integral_sq_gaussianReal]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  nlinarith [sq_nonneg p]

-- For independent centred Gaussian variables `A` and `W`, integrating over `W` first: the mean
-- square of `g(A) (α A + W)/σ - c` is at least `Var W / σ²` times the mean square of `g(A)`.
private lemma lintegral_lower [IsProbabilityMeasure P] {A W : Ω → ℝ} (hA : AEMeasurable A P)
    (hW : AEMeasurable W P) (hind : IndepFun A W P) {vA vW : ℝ≥0}
    (hmA : P.map A = gaussianReal 0 vA) (hmW : P.map W = gaussianReal 0 vW) {g : ℝ → ℝ}
    (hg : Measurable g) (α σ c : ℝ) :
    ENNReal.ofReal (vW / σ ^ 2) * ∫⁻ ω, ENNReal.ofReal (g (A ω) ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((g (A ω) * ((α * A ω + W ω) / σ) - c) ^ 2) ∂P := by
  have hmap : P.map (fun ω => (A ω, W ω)) = (gaussianReal 0 vA).prod (gaussianReal 0 vW) := by
    rw [hind.map_prod_eq_prod_map_map hA hW, hmA, hmW]
  have hH : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((g p.1 * ((α * p.1 + p.2) / σ) - c) ^ 2) := by
    fun_prop
  have hR : ∫⁻ ω, ENNReal.ofReal ((g (A ω) * ((α * A ω + W ω) / σ) - c) ^ 2) ∂P =
      ∫⁻ a, ∫⁻ w, ENNReal.ofReal ((g a * ((α * a + w) / σ) - c) ^ 2) ∂gaussianReal 0 vW
        ∂gaussianReal 0 vA := by
    rw [← lintegral_prod _ hH.aemeasurable, ← hmap, lintegral_map' hH.aemeasurable (hA.prodMk hW)]
  have hg2 : Measurable fun a => ENNReal.ofReal (g a ^ 2) := by fun_prop
  have hL : ∫⁻ ω, ENNReal.ofReal (g (A ω) ^ 2) ∂P =
      ∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂gaussianReal 0 vA := by
    rw [← hmA, lintegral_map' hg2.aemeasurable hA]
  rw [hR, hL, ← lintegral_const_mul _ hg2]
  refine lintegral_mono fun a => ?_
  have h := ofReal_le_lintegral_sq (g a * α * a / σ - c) (g a / σ) vW
  have e1 : ENNReal.ofReal (vW / σ ^ 2) * ENNReal.ofReal (g a ^ 2) =
      ENNReal.ofReal ((g a / σ) ^ 2 * vW) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [e1]
  refine h.trans (le_of_eq ?_)
  congr 1
  funext w
  congr 2
  ring

-- Monomials are integrable under a centred Gaussian law.
private lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0∞)
    (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

-- The third moment of a centred Gaussian law is zero.
private lemma integral_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂gaussianReal 0 v = 0 := by
  have h : ∫ x, x ^ 3 ∂gaussianReal 0 v = -∫ x, x ^ 3 ∂gaussianReal 0 v := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg (μ := 0)]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop), ← integral_neg]
    congr 1; funext x; ring
  linarith

-- A polynomial of degree at most four.
private def poly (c₀ c₁ c₂ c₃ c₄ x : ℝ) : ℝ := c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4

-- Polynomials of degree at most four are integrable under a centred Gaussian law.
private lemma integrable_poly (v : ℝ≥0) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Integrable (poly c₀ c₁ c₂ c₃ c₄) (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa using integrable_pow_gaussianReal v 1
  exact ((((integrable_const c₀).add (h1.const_mul c₁)).add
    ((integrable_pow_gaussianReal v 2).const_mul c₂)).add
    ((integrable_pow_gaussianReal v 3).const_mul c₃)).add
    ((integrable_pow_gaussianReal v 4).const_mul c₄)

-- Integrals of polynomials of degree at most four under a centred Gaussian law.
private lemma integral_poly (v : ℝ≥0) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x, poly c₀ c₁ c₂ c₃ c₄ x ∂gaussianReal 0 v = c₀ + c₂ * v + c₄ * (3 * v ^ 2) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa using integrable_pow_gaussianReal v 1
  have i2 := integrable_pow_gaussianReal v 2
  have i3 := integrable_pow_gaussianReal v 3
  have i4 := integrable_pow_gaussianReal v 4
  unfold poly
  rw [integral_add (f := fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
      (g := fun x : ℝ => c₄ * x ^ 4)
      ((((integrable_const c₀).add (h1.const_mul c₁)).add (i2.const_mul c₂)).add
        (i3.const_mul c₃)) (i4.const_mul c₄),
    integral_add (f := fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2) (g := fun x : ℝ => c₃ * x ^ 3)
      (((integrable_const c₀).add (h1.const_mul c₁)).add (i2.const_mul c₂)) (i3.const_mul c₃),
    integral_add (f := fun x : ℝ => c₀ + c₁ * x) (g := fun x : ℝ => c₂ * x ^ 2)
      ((integrable_const c₀).add (h1.const_mul c₁)) (i2.const_mul c₂),
    integral_add (f := fun _ : ℝ => c₀) (g := fun x : ℝ => c₁ * x) (integrable_const c₀)
      (h1.const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, integral_id_gaussianReal, integral_sq_gaussianReal,
    integral_pow_three_gaussianReal, integral_pow_four_gaussianReal]
  simp

-- First two moments of `(c + a)(α a + w)/σ` for independent centred Gaussian `a` and `w`.
private lemma moments_prod (vA vW : ℝ≥0) (c α σ : ℝ) :
    ∫ p, (c + p.1) * ((α * p.1 + p.2) / σ) ∂(gaussianReal 0 vA).prod (gaussianReal 0 vW) =
      α * vA / σ ∧
    ∫ p, ((c + p.1) * ((α * p.1 + p.2) / σ)) ^ 2 ∂(gaussianReal 0 vA).prod (gaussianReal 0 vW) =
      (α ^ 2 * (c ^ 2 * vA + 3 * vA ^ 2) + (c ^ 2 + vA) * vW) / σ ^ 2 ∧
    Integrable (fun p : ℝ × ℝ => ((c + p.1) * ((α * p.1 + p.2) / σ)) ^ 2)
      ((gaussianReal 0 vA).prod (gaussianReal 0 vW)) := by
  set ν := (gaussianReal 0 vA).prod (gaussianReal 0 vW)
  have one : ∀ y, poly 1 0 0 0 0 y = 1 := fun y => by simp [poly]
  have idw : ∀ y, poly 0 1 0 0 0 y = y := fun y => by simp [poly]
  have sqw : ∀ y, poly 0 0 1 0 0 y = y ^ 2 := fun y => by simp [poly]
  have e1 : (fun p : ℝ × ℝ => (c + p.1) * ((α * p.1 + p.2) / σ)) = fun p =>
      σ⁻¹ * (poly 0 (c * α) α 0 0 p.1 * poly 1 0 0 0 0 p.2 +
        poly c 1 0 0 0 p.1 * poly 0 1 0 0 0 p.2) := by
    funext p; rw [one, idw]; simp only [poly]; field_simp; ring
  have e2 : (fun p : ℝ × ℝ => ((c + p.1) * ((α * p.1 + p.2) / σ)) ^ 2) = fun p =>
      (σ ^ 2)⁻¹ * ((poly 0 0 (α ^ 2 * c ^ 2) (2 * α ^ 2 * c) (α ^ 2) p.1 * poly 1 0 0 0 0 p.2 +
        poly 0 (2 * α * c ^ 2) (4 * α * c) (2 * α) 0 p.1 * poly 0 1 0 0 0 p.2) +
        poly (c ^ 2) (2 * c) 1 0 0 p.1 * poly 0 0 1 0 0 p.2) := by
    funext p; rw [one, idw, sqw]; simp only [poly]; field_simp; ring
  have iA := (integrable_poly vA 0 (c * α) α 0 0).mul_prod (integrable_poly vW 1 0 0 0 0)
  have iB := (integrable_poly vA c 1 0 0 0).mul_prod (integrable_poly vW 0 1 0 0 0)
  have jA := (integrable_poly vA 0 0 (α ^ 2 * c ^ 2) (2 * α ^ 2 * c) (α ^ 2)).mul_prod
    (integrable_poly vW 1 0 0 0 0)
  have jB := (integrable_poly vA 0 (2 * α * c ^ 2) (4 * α * c) (2 * α) 0).mul_prod
    (integrable_poly vW 0 1 0 0 0)
  have jC := (integrable_poly vA (c ^ 2) (2 * c) 1 0 0).mul_prod (integrable_poly vW 0 0 1 0 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, integral_const_mul, integral_add iA iB, integral_prod_mul, integral_prod_mul,
      integral_poly, integral_poly, integral_poly, integral_poly]
    field_simp
    ring
  · rw [e2, integral_const_mul, integral_add (f := fun p : ℝ × ℝ =>
        poly 0 0 (α ^ 2 * c ^ 2) (2 * α ^ 2 * c) (α ^ 2) p.1 * poly 1 0 0 0 0 p.2 +
          poly 0 (2 * α * c ^ 2) (4 * α * c) (2 * α) 0 p.1 * poly 0 1 0 0 0 p.2)
        (jA.add jB) jC, integral_add jA jB,
      integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_poly, integral_poly,
      integral_poly, integral_poly, integral_poly, integral_poly]
    field_simp
    ring
  · rw [e2]
    exact ((jA.add jB).add jC).const_mul _

/-! ### The coefficients of the outcome and of the score -/

-- Coefficients of the outcome minus `θ`.
private noncomputable def aCoef (n : ℕ) (σ s : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => σ / n) (fun _ => s / √n)

-- Coefficients of the sum of the action noises.
private def eCoef (n : ℕ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

-- The variance of the outcome.
private noncomputable def varOutcome (n : ℕ) (σ s : ℝ) : ℝ := σ ^ 2 / n + s ^ 2

-- The coefficient of the regression of the sum of the action noises on the outcome.
private noncomputable def slope (n : ℕ) (σ s : ℝ) : ℝ := σ / varOutcome n σ s

-- Coefficients of the part of the sum of the action noises not explained by the outcome.
private noncomputable def wCoef (n : ℕ) (σ s : ℝ) : Fin n ⊕ Fin n → ℝ :=
  fun i => eCoef n i - slope n σ s * aCoef n σ s i

private lemma sum_aCoef_sq (hn : 0 < n) (σ s : ℝ) :
    ∑ i, aCoef n σ s i ^ 2 = varOutcome n σ s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs' : √(n : ℝ) ≠ 0 := by positivity
  simp only [aCoef, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, varOutcome, div_pow, hs]
  field_simp

private lemma sum_aCoef_eCoef (hn : 0 < n) (σ s : ℝ) : ∑ i, aCoef n σ s i * eCoef n i = σ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [aCoef, eCoef, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  field_simp

private lemma sum_eCoef_sq (n : ℕ) : ∑ i, eCoef n i ^ 2 = n := by
  simp [eCoef, Fintype.sum_sum_type]

private lemma varOutcome_pos (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    0 < varOutcome n σ s := by
  unfold varOutcome
  have : 0 < σ ^ 2 / n := by positivity
  positivity

private lemma sum_aCoef_wCoef (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    ∑ i, aCoef n σ s i * wCoef n σ s i = 0 := by
  have hv := (varOutcome_pos hn hσ s).ne'
  simp only [wCoef, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ i, aCoef n σ s i * (slope n σ s * aCoef n σ s i) =
      slope n σ s * ∑ i, aCoef n σ s i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, sum_aCoef_eCoef hn, sum_aCoef_sq hn, slope, div_mul_cancel₀ _ hv, sub_self]

private lemma sum_wCoef_sq (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    ∑ i, wCoef n σ s i ^ 2 = n ^ 2 * s ^ 2 / (σ ^ 2 + n * s ^ 2) := by
  have hv := (varOutcome_pos hn hσ s).ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hexp : ∀ i, wCoef n σ s i ^ 2 = eCoef n i ^ 2 -
      2 * slope n σ s * (aCoef n σ s i * eCoef n i) + slope n σ s ^ 2 * aCoef n σ s i ^ 2 := by
    intro i; simp only [wCoef]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eCoef_sq, sum_aCoef_eCoef hn, sum_aCoef_sq hn, slope]
  have hd : σ ^ 2 + n * s ^ 2 ≠ 0 := by
    have : 0 < σ ^ 2 := by positivity
    positivity
  unfold varOutcome at hv ⊢
  field_simp
  ring

omit [MeasurableSpace Ω] in
-- The outcome is `θ` plus a linear combination of the noises.
private lemma outcome_eq (hn : 0 < n) (θ σ s : ℝ) (ε ξ : Fin n → Ω → ℝ) (ω : Ω) :
    outcome θ σ s ε ξ ω = θ + lin ε ξ (aCoef n σ s) ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [outcome, action, lin, aCoef, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    noise, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, (θ + σ * ε k ω) / n = θ + ∑ k : Fin n, σ / n * ε k ω := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h1, add_assoc]

omit [MeasurableSpace Ω] in
-- The likelihood-ratio estimate in terms of the outcome and of an independent part.
private lemma likelihoodRatioEstimate_eq (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (f : ℝ → ℝ)
    (b θ s : ℝ) (ε ξ : Fin n → Ω → ℝ) (ω : Ω) :
    likelihoodRatioEstimate f b θ σ s ε ξ ω =
      (f (θ + lin ε ξ (aCoef n σ s) ω) - b) *
        ((slope n σ s * lin ε ξ (aCoef n σ s) ω + lin ε ξ (wCoef n σ s) ω) / σ) := by
  rw [likelihoodRatioEstimate, outcome_eq hn]
  congr 1
  have h1 : ∑ k, (action θ σ ε k ω - θ) / σ ^ 2 = lin ε ξ (eCoef n) ω / σ := by
    simp only [action, lin, eCoef, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, noise,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [h1]
  congr 1
  simp only [lin, wCoef, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- A linear combination of the noises is almost everywhere measurable.
private lemma aemeasurable_lin {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (c : Fin n ⊕ Fin n → ℝ) : AEMeasurable (lin ε ξ c) P :=
  (hasGaussianLaw_pair hP c c).fst.aemeasurable

-- The squared extended norm of a real number.
private lemma enorm_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-! ### Theorems -/

/-- **For $n \ge 1$ and independent standard Gaussian noises, the outcome of $n$ noisy steps has the
Gaussian law with mean $\theta$ and variance $\sigma^2/n + s^2$.** Let $P$ be a probability measure,
$n \ge 1$, and let $\varepsilon_0, \dots, \varepsilon_{n-1}, \xi_0, \dots, \xi_{n-1}$ be independent
random variables with the standard Gaussian law. For reals $\theta$, $\sigma$ and $s$ let
$u_k = \theta + \sigma \varepsilon_k$ and $x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$. Then
$x_n$ has the Gaussian law with mean $\theta$ and variance $\sigma^2/n + s^2$.

Source: derived here. -/
theorem outcome_hasLaw [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (hn : 0 < n) (θ σ s : ℝ) :
    HasLaw (outcome θ σ s ε ξ) (gaussianReal θ (σ ^ 2 / n + s ^ 2).toNNReal) P := by
  have hA := aemeasurable_lin hP (aCoef n σ s)
  have heq : outcome θ σ s ε ξ = (· + θ) ∘ lin ε ξ (aCoef n σ s) := by
    funext ω; rw [Function.comp_apply, outcome_eq hn, add_comm]
  refine ⟨?_, ?_⟩
  · rw [heq]; exact (measurable_add_const θ).comp_aemeasurable hA
  · rw [heq, ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const θ).aemeasurable hA,
      map_lin hP, gaussianReal_map_add_const, zero_add, sum_aCoef_sq hn]
    rfl

/-- **For $n \ge 1$, $\sigma \ne 0$, independent standard Gaussian noises, every measurable payoff
$f$ and every constant baseline $b$, the variance of the likelihood-ratio estimate is at least
$n^2 s^2/(\sigma^2(\sigma^2 + n s^2))$ times the mean of $(f(x_n) - b)^2$.** Let $P$ be a
probability measure, $n \ge 1$, and let
$\varepsilon_0, \dots, \varepsilon_{n-1}, \xi_0, \dots, \xi_{n-1}$ be independent random variables
with the standard Gaussian law. For reals $\theta$, $\sigma$ and $s$ let
$u_k = \theta + \sigma \varepsilon_k$ and $x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$. Let
$\sigma \ne 0$, let $f : \mathbb{R} \to \mathbb{R}$ be measurable, let $b$ be a real number and let
$G_b = (f(x_n) - b) \sum_{k < n} (u_k - \theta)/\sigma^2$. Write
$c_n = n^2 s^2/(\sigma^2(\sigma^2 + n s^2))$. Then

1. $c_n\, \mathbb{E}(f(x_n) - b)^2 \le \mathrm{Var}\, G_b$ in $[0, \infty]$, where the mean of the
   nonnegative variable $(f(x_n) - b)^2$ may be $\infty$ and the variance of $G_b$ is $\infty$ when
   $G_b$ is not square integrable;
2. if $f(x_n)$ is square integrable, $c_n \mathrm{Var}\, f(x_n) \le \mathrm{Var}\, G_b$;
3. if $\sigma^2 \le n s^2$, then $c_n \ge n/(2\sigma^2)$.

For $s = 0$ the factor $c_n$ is $0$ and item 1 says nothing; a payoff equal to $b$ almost surely
gives $0$ on the left.

Source: in substance, the growth of the variance of likelihood-ratio estimates as the time step
tends to $0$ is in R. Munos, *Policy gradient in continuous time*, Journal of Machine Learning
Research 7 (2006), for deterministic dynamics, where the noise is in the actions only. Derived
here: the bound with noise in the dynamics, for every measurable payoff and every constant
baseline, and its factor $c_n$. -/
theorem likelihood_ratio_variance_ge [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (θ s b : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ENNReal.ofReal (n ^ 2 * s ^ 2 / (σ ^ 2 * (σ ^ 2 + n * s ^ 2))) *
        ∫⁻ ω, ENNReal.ofReal ((f (outcome θ σ s ε ξ ω) - b) ^ 2) ∂P ≤
      evariance (likelihoodRatioEstimate f b θ σ s ε ξ) P ∧
    (MemLp (fun ω => f (outcome θ σ s ε ξ ω)) 2 P →
      ENNReal.ofReal (n ^ 2 * s ^ 2 / (σ ^ 2 * (σ ^ 2 + n * s ^ 2)) *
          variance (fun ω => f (outcome θ σ s ε ξ ω)) P) ≤
        evariance (likelihoodRatioEstimate f b θ σ s ε ξ) P) ∧
    (σ ^ 2 ≤ n * s ^ 2 → n / (2 * σ ^ 2) ≤ n ^ 2 * s ^ 2 / (σ ^ 2 * (σ ^ 2 + n * s ^ 2))) := by
  have hA := aemeasurable_lin hP (aCoef n σ s)
  have hW := aemeasurable_lin hP (wCoef n σ s)
  have hind := indepFun_lin hP (sum_aCoef_wCoef hn hσ s)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hd : 0 < σ ^ 2 + n * s ^ 2 := by positivity
  have hvW : (((∑ i, wCoef n σ s i ^ 2).toNNReal : ℝ≥0) : ℝ) =
      n ^ 2 * s ^ 2 / (σ ^ 2 + n * s ^ 2) := by
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _), sum_wCoef_sq hn hσ]
  have hfac : n ^ 2 * s ^ 2 / (σ ^ 2 * (σ ^ 2 + n * s ^ 2)) =
      n ^ 2 * s ^ 2 / (σ ^ 2 + n * s ^ 2) / σ ^ 2 := by
    rw [div_div, mul_comm (σ ^ 2)]
  have key : ENNReal.ofReal (n ^ 2 * s ^ 2 / (σ ^ 2 * (σ ^ 2 + n * s ^ 2))) *
        ∫⁻ ω, ENNReal.ofReal ((f (outcome θ σ s ε ξ ω) - b) ^ 2) ∂P ≤
      evariance (likelihoodRatioEstimate f b θ σ s ε ξ) P := by
    have h := lintegral_lower hA hW hind (map_lin hP _) (map_lin hP _)
      (g := fun a => f (θ + a) - b) (by fun_prop) (slope n σ s) σ
      (P[likelihoodRatioEstimate f b θ σ s ε ξ])
    rw [hvW, ← hfac] at h
    simp_rw [outcome_eq hn]
    refine h.trans (le_of_eq ?_)
    unfold evariance
    refine lintegral_congr fun ω => ?_
    rw [enorm_sq, likelihoodRatioEstimate_eq hn hσ]
  refine ⟨key, fun hF => ?_, fun h => ?_⟩
  · refine le_trans ?_ key
    have hm : AEStronglyMeasurable (fun ω => f (outcome θ σ s ε ξ ω)) P :=
      (hf.comp_aemeasurable (outcome_hasLaw hP hn θ σ s).aemeasurable).aestronglyMeasurable
    have hFb : MemLp (fun ω => f (outcome θ σ s ε ξ ω) - b) 2 P := hF.sub (memLp_const b)
    rw [← ofReal_integral_eq_lintegral_ofReal hFb.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← variance_sub_const hm b]
    exact variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h (mul_pos hn' hσ2).le
    nlinarith

/-- **For $n \ge 1$, independent standard Gaussian noises and a differentiable payoff $f$ with
$|f'| \le M$, the pathwise estimate $f'(x_n)$ has as mean the derivative in $\theta$ of the mean
payoff, and a variance equal to that of $f'(Y)$, $Y$ Gaussian with mean $\theta$ and variance
$\sigma^2/n + s^2$, and at most $M^2$.** Let $P$ be a probability measure, $n \ge 1$, and let
$\varepsilon_0, \dots, \varepsilon_{n-1}, \xi_0, \dots, \xi_{n-1}$ be independent random variables
with the standard Gaussian law. For reals $\theta$, $\sigma$ and $s$ let
$u_k = \theta + \sigma \varepsilon_k$ and $x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$. Write
$x_n(\theta')$ for the outcome with the actions $\theta' + \sigma \varepsilon_k$. Let
$f : \mathbb{R} \to \mathbb{R}$ be differentiable with $|f'(x)| \le M$ for every $x$. Then

1. the map $\theta' \mapsto \mathbb{E} f(x_n(\theta'))$ has at $\theta$ the derivative
   $\mathbb{E} f'(x_n(\theta))$;
2. $\mathrm{Var}\, f'(x_n) = \mathrm{Var}\, f'(Y)$ for $Y$ Gaussian with mean $\theta$ and variance
   $\sigma^2/n + s^2$;
3. $\mathrm{Var}\, f'(x_n) \le M^2$, for every $n \ge 1$, $\sigma$ and $s$.

Source: in substance, the pathwise estimate and a variance that does not grow as the time step
tends to $0$ are in R. Munos, *Policy gradient in continuous time*, Journal of Machine Learning
Research 7 (2006), for deterministic dynamics. Derived here: the three items for the integrator
with noise in the dynamics. -/
theorem pathwise_estimate [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ}
    (hP : IsStepNoise P n ε ξ) (hn : 0 < n) (θ σ s : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M : ℝ} (hM : ∀ x, |deriv f x| ≤ M) :
    HasDerivAt (fun θ' => ∫ ω, f (outcome θ' σ s ε ξ ω) ∂P)
      (∫ ω, pathwiseEstimate f θ σ s ε ξ ω ∂P) θ ∧
    variance (pathwiseEstimate f θ σ s ε ξ) P =
      variance (deriv f) (gaussianReal θ (σ ^ 2 / n + s ^ 2).toNNReal) ∧
    variance (pathwiseEstimate f θ σ s ε ξ) P ≤ M ^ 2 := by
  have hA := aemeasurable_lin hP (aCoef n σ s)
  have hAint : Integrable (lin ε ξ (aCoef n σ s)) P := (memLp_lin hP _ 1).integrable le_rfl
  have hout : ∀ θ', outcome θ' σ s ε ξ = fun ω => θ' + lin ε ξ (aCoef n σ s) ω :=
    fun θ' => funext fun ω => outcome_eq hn θ' σ s ε ξ ω
  have hfm : Measurable f := hf.continuous.measurable
  have hdm : Measurable (deriv f) := measurable_deriv f
  have hlip : ∀ x, |f x| ≤ |f 0| + M * |x| := by
    intro x
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := M)
      (fun y _ => hf y) (fun y _ => by simpa only [Real.norm_eq_abs] using hM y)
      (Set.mem_univ 0) (Set.mem_univ x)
    simp only [Real.norm_eq_abs, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hint : Integrable (fun ω => f (outcome θ σ s ε ξ ω)) P := by
    rw [hout]
    refine Integrable.mono' ((integrable_const (|f 0| + M * |θ|)).add (hAint.abs.const_mul M))
      (hfm.comp_aemeasurable (hA.const_add θ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := hlip (θ + lin ε ξ (aCoef n σ s) ω)
    have h2 := abs_add_le θ (lin ε ξ (aCoef n σ s) ω)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := θ)
    (F := fun θ' ω => f (outcome θ' σ s ε ξ ω))
    (F' := fun θ' ω => deriv f (outcome θ' σ s ε ξ ω)) (bound := fun _ => M)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x => by
      rw [hout]; exact (hfm.comp_aemeasurable (hA.const_add x)).aestronglyMeasurable)
    hint
    (by rw [hout]; exact (hdm.comp_aemeasurable (hA.const_add θ)).aestronglyMeasurable)
    (ae_of_all _ fun ω x _ => by simpa only [Real.norm_eq_abs] using hM _)
    (integrable_const M)
    (ae_of_all _ fun ω x _ => by
      simp only [hout]
      exact ((hf _).hasDerivAt).comp_add_const x _)
  have hlaw := outcome_hasLaw hP hn θ σ s
  have hvar : variance (pathwiseEstimate f θ σ s ε ξ) P =
      variance (deriv f) (gaussianReal θ (σ ^ 2 / n + s ^ 2).toNNReal) := by
    rw [← hlaw.map_eq, variance_map hdm.aemeasurable hlaw.aemeasurable]
    rfl
  refine ⟨hd.2, hvar, ?_⟩
  have hm : AEStronglyMeasurable (pathwiseEstimate f θ σ s ε ξ) P :=
    (hdm.comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable
  refine (variance_le_expectation_sq hm).trans ?_
  have hle : ∀ ω, (pathwiseEstimate f θ σ s ε ξ ^ 2) ω ≤ M ^ 2 := by
    intro ω
    simp only [Pi.pow_apply, pathwiseEstimate]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  calc ∫ ω, (pathwiseEstimate f θ σ s ε ξ ^ 2) ω ∂P ≤ ∫ _, M ^ 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _)
          (ae_of_all _ hle)
    _ = M ^ 2 := by simp

/-- **For $n \ge 1$, $\sigma \ne 0$, independent standard Gaussian noises and the payoff $f(x) = x$,
the likelihood-ratio estimate with constant baseline $b$ has mean $1$ and variance
$n(s^2 + (\theta - b)^2)/\sigma^2 + 2$, smallest at $b = \theta$; the pathwise estimate is $1$.**
Let $P$ be a probability measure, $n \ge 1$, and let
$\varepsilon_0, \dots, \varepsilon_{n-1}, \xi_0, \dots, \xi_{n-1}$ be independent random variables
with the standard Gaussian law. For reals $\theta$, $\sigma$ and $s$ let
$u_k = \theta + \sigma \varepsilon_k$ and $x_n = \sum_{k < n} (u_k/n + (s/\sqrt{n})\, \xi_k)$. Let
$\sigma \ne 0$, let $b$ be a real number and let
$G_b = (x_n - b) \sum_{k < n} (u_k - \theta)/\sigma^2$. Then

1. $\mathbb{E}\, G_b = 1$;
2. $\mathrm{Var}\, G_b = n(s^2 + (\theta - b)^2)/\sigma^2 + 2$;
3. $\mathrm{Var}\, G_b \ge n s^2/\sigma^2 + 2$, with equality at $b = \theta$ by item 2;
4. the pathwise estimate, the derivative $1$ of $x \mapsto x$ at $x_n$, is $1$ at every point.

Source: derived here. -/
theorem linear_payoff [IsProbabilityMeasure P] {ε ξ : Fin n → Ω → ℝ} (hP : IsStepNoise P n ε ξ)
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (θ s b : ℝ) :
    ∫ ω, likelihoodRatioEstimate id b θ σ s ε ξ ω ∂P = 1 ∧
    variance (likelihoodRatioEstimate id b θ σ s ε ξ) P =
      n * (s ^ 2 + (θ - b) ^ 2) / σ ^ 2 + 2 ∧
    n * s ^ 2 / σ ^ 2 + 2 ≤ variance (likelihoodRatioEstimate id b θ σ s ε ξ) P ∧
    (∀ ω, pathwiseEstimate id θ σ s ε ξ ω = 1) := by
  have hA := aemeasurable_lin hP (aCoef n σ s)
  have hW := aemeasurable_lin hP (wCoef n σ s)
  have hind := indepFun_lin hP (sum_aCoef_wCoef hn hσ s)
  have hpair := hA.prodMk hW
  have hmap : P.map (fun ω => (lin ε ξ (aCoef n σ s) ω, lin ε ξ (wCoef n σ s) ω)) =
      (gaussianReal 0 (∑ i, aCoef n σ s i ^ 2).toNNReal).prod
        (gaussianReal 0 (∑ i, wCoef n σ s i ^ 2).toNNReal) := by
    rw [hind.map_prod_eq_prod_map_map hA hW, map_lin hP, map_lin hP]
  have hΦ : Continuous fun p : ℝ × ℝ => (θ - b + p.1) * ((slope n σ s * p.1 + p.2) / σ) := by
    fun_prop
  have hG : likelihoodRatioEstimate id b θ σ s ε ξ =
      (fun p : ℝ × ℝ => (θ - b + p.1) * ((slope n σ s * p.1 + p.2) / σ)) ∘
        (fun ω => (lin ε ξ (aCoef n σ s) ω, lin ε ξ (wCoef n σ s) ω)) := by
    funext ω
    rw [likelihoodRatioEstimate_eq hn hσ, Function.comp_apply, id]
    ring
  obtain ⟨m1, m2, hint2⟩ := moments_prod (∑ i, aCoef n σ s i ^ 2).toNNReal
    (∑ i, wCoef n σ s i ^ 2).toNNReal (θ - b) (slope n σ s) σ
  have hvA : (((∑ i, aCoef n σ s i ^ 2).toNNReal : ℝ≥0) : ℝ) = varOutcome n σ s := by
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _), sum_aCoef_sq hn]
  have hvW : (((∑ i, wCoef n σ s i ^ 2).toNNReal : ℝ≥0) : ℝ) =
      n ^ 2 * s ^ 2 / (σ ^ 2 + n * s ^ 2) := by
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _), sum_wCoef_sq hn hσ]
  rw [hvA, hvW] at m2
  rw [hvA] at m1
  have hv := varOutcome_pos hn hσ s
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hd : 0 < σ ^ 2 + n * s ^ 2 := by positivity
  have hmean : ∫ ω, likelihoodRatioEstimate id b θ σ s ε ξ ω ∂P = 1 := by
    rw [hG]
    refine (integral_map hpair hΦ.aestronglyMeasurable).symm.trans ?_
    rw [hmap, m1, slope, div_mul_cancel₀ _ hv.ne', div_self hσ]
  have hvar : variance (likelihoodRatioEstimate id b θ σ s ε ξ) P =
      n * (s ^ 2 + (θ - b) ^ 2) / σ ^ 2 + 2 := by
    rw [hG, ← variance_map hΦ.aemeasurable hpair, hmap,
      variance_eq_sub ((memLp_two_iff_integrable_sq hΦ.aestronglyMeasurable).2 hint2)]
    simp only [Pi.pow_apply]
    rw [m2, m1, slope]
    unfold varOutcome at hv ⊢
    field_simp
    ring
  refine ⟨hmean, hvar, ?_, fun ω => by simp [pathwiseEstimate]⟩
  rw [hvar]
  have : 0 ≤ n * (θ - b) ^ 2 / σ ^ 2 := by positivity
  rw [mul_add, add_div]
  linarith

end Cslib.MachineLearning.NoisyStepsGradient
