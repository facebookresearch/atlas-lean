/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.LinearRegression
public import CSLibExt.MachineLearning.Bandit.ThompsonSampling
import MathlibExt.Probability.Distributions.GaussianIndependentCombination

/-!
# Thompson sampling by refitting on noisy rewards

Thompson sampling plays an arm according to a draw from the posterior law of its mean. Many
programs have no posterior, only a fit. Can noise do the same job: add random numbers to the
rewards, fit again, and play the arm with the best fit? For one feature, normal noise and a
normal prior, it can, if the prior guess is perturbed too.

The setting: responses $y_i$ observed at known inputs $x_i \in \mathbb{R}$, $i = 1, \dots, n$, a
noise variance $\sigma^2 > 0$, and a prior $N(m_0, s_0)$ with $s_0 > 0$ for the unknown weight.
The refit minimizes $\sum_i (y_i + z_i - x_i \theta)^2/\sigma^2 + (\theta - w)^2/s_0$ over
$\theta$, with perturbations $z_i$ of the responses and a prior guess $w$.

* `refitLoss`: this objective, for given perturbations $z$ and prior guess $w$.
* `refit`: the refitted value $\tilde\theta = B/A$, with $A = \sum_i x_i^2/\sigma^2 + 1/s_0$ and
  $B = \sum_i x_i (y_i + z_i)/\sigma^2 + w/s_0$.
* `refit_unique_minimizer`: for $s_0, \sigma^2 > 0$, $\tilde\theta$ is the only minimizer of the
  objective, and it equals
  $(\sigma^2 w + s_0 \sum_i x_i (y_i + z_i))/(\sigma^2 + s_0 \sum_i x_i^2)$, the formula of the
  posterior mean with prior mean $w$ and responses $y_i + z_i$.
* `refit_hasLaw_posterior`: if $s_0, \sigma^2 > 0$ and $w, z_1, \dots, z_n$ are independent with
  laws $N(m_0, s_0)$ and $N(0, \sigma^2)$, then for every $y$ the law of $\tilde\theta$ is the
  normal law with the posterior mean
  $m = (\sigma^2 m_0 + s_0 \sum_i x_i y_i)/(\sigma^2 + s_0 \sum_i x_i^2)$ and the posterior variance
  $v = s_0 \sigma^2/(\sigma^2 + s_0 \sum_i x_i^2)$, and for almost every $y$ it is the posterior law
  of the weight given the responses $y$.
* `refit_fixed_prior_guess`: if $s_0, \sigma^2 > 0$, the prior guess is fixed at the prior mean,
  $w = m_0$, and $z_1, \dots, z_n$ are independent with law $N(0, \sigma^2)$, then for every $y$ the
  refitted value has the normal law with mean $m$ and variance $v(1 - v/s_0)$, where
  $0 \le v(1 - v/s_0) < v$; this variance is $0$, and $\tilde\theta = m_0$ with probability one,
  exactly when all $x_i$ are $0$, in particular without data.
* `refit_thompson_sampling`: for $K \ge 1$ arms with positive prior and noise variances, each
  refitted as in `refit_hasLaw_posterior` with its own parameters and data, the pairs (prior guess,
  perturbations) of different arms being independent, the vector of refitted values has the product
  of the posterior laws of the arms as its law, ties have probability $0$, and the arm of largest
  refitted value, with a fixed rule among tied arms, is arm $j$ with the probability, under the
  product, that the value of arm $j$ exceeds the values of all other arms.

**Reading.** To explore like Thompson sampling without a posterior, perturb each response with fresh
normal noise of variance $\sigma^2$, the variance of the observation noise, perturb the prior guess
with normal noise of variance $s_0$, the prior variance, refit, and play the arm of largest refitted
value. With one feature and normal laws the refitted value then has exactly the posterior law, for
almost every vector of responses. Perturbing the responses alone gives the right mean and a smaller
variance; an arm whose inputs are all $0$, in particular an arm without data, then has its prior
mean as refitted value with no spread, so its prior variance $s_0$ plays no role in how often it is
played (not formalized). The vector of the means of the arms has the product of the posterior laws
as its posterior law when the priors and the data of the arms are independent (not formalized).

Not claimed: other laws of the rewards, fits other than the penalized least squares above,
perturbations of another size, regret bounds.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §3.3.1–3.3.2 (not read;
  unverified).
* K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 11
  (Bayesian linear regression) (not read; unverified).
* Harrington, Ho and Meshkat, *A parameter-free model comparison test using differential algebra*,
  Complexity 2019, Section 4.1, equation (4.1) of the preprint arXiv:1603.09730v1 (not read;
  unverified).
* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bayesian
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit.RefitOnNoisyRewards

variable {n : ℕ}

/-- **The objective of the refit.** For a prior variance $s_0 \ge 0$, a noise variance
$\sigma^2 \ge 0$, inputs $x \in \mathbb{R}^n$, responses $y \in \mathbb{R}^n$, perturbations
$z \in \mathbb{R}^n$ of the responses, a prior guess $w \in \mathbb{R}$ and a value
$\theta \in \mathbb{R}$, the objective is the real number
$\sum_i (y_i + z_i - x_i \theta)^2/\sigma^2 + (\theta - w)^2/s_0$, a quotient by $0$ being read
as $0$.

Source: introduced here.
-/
noncomputable def refitLoss (s₀ σ2 : ℝ≥0) (x y z : Fin n → ℝ) (w θ : ℝ) : ℝ :=
  ∑ i, (y i + z i - x i * θ) ^ 2 / σ2 + (θ - w) ^ 2 / s₀

/-- **The refitted value.** For a prior variance $s_0 \ge 0$, a noise variance $\sigma^2 \ge 0$,
inputs $x \in \mathbb{R}^n$, responses $y \in \mathbb{R}^n$, perturbations $z \in \mathbb{R}^n$ of
the responses and a prior guess $w \in \mathbb{R}$, the refitted value is the real number
$\bigl(\sum_i x_i (y_i + z_i)/\sigma^2 + w/s_0\bigr)/\bigl(\sum_i x_i^2/\sigma^2 + 1/s_0\bigr)$, a
quotient by $0$ being read as $0$.

Source: introduced here.
-/
noncomputable def refit (s₀ σ2 : ℝ≥0) (x y z : Fin n → ℝ) (w : ℝ) : ℝ :=
  (∑ i, x i * (y i + z i) / σ2 + w / s₀) / (∑ i, x i ^ 2 / σ2 + 1 / s₀)

-- The refit objective is a quadratic function of the fitted value.
private lemma refitLoss_eq (s₀ σ2 : ℝ≥0) (x y z : Fin n → ℝ) (w θ : ℝ) :
    refitLoss s₀ σ2 x y z w θ =
      (∑ i, x i ^ 2 / σ2 + 1 / s₀) * θ ^ 2 - 2 * (∑ i, x i * (y i + z i) / σ2 + w / s₀) * θ +
        (∑ i, (y i + z i) ^ 2 / σ2 + w ^ 2 / s₀) := by
  have h : ∀ i, (y i + z i - x i * θ) ^ 2 / (σ2 : ℝ) =
      x i ^ 2 / σ2 * θ ^ 2 - 2 * (x i * (y i + z i) / σ2) * θ + (y i + z i) ^ 2 / σ2 :=
    fun i ↦ by ring
  simp only [refitLoss, h, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  ring

-- The total precision, the denominator of the refitted value, is positive.
private lemma precision_pos {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (x : Fin n → ℝ) :
    0 < ∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀ := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have h0 : 0 ≤ ∑ i, x i ^ 2 / (σ2 : ℝ) := sum_nonneg fun i _ ↦ by positivity
  exact add_pos_of_nonneg_of_pos h0 (one_div_pos.2 hs)

-- The refitted value is the posterior mean with the perturbed responses and prior mean.
private lemma refit_eq_linRegPostMean {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0)
    (x y z : Fin n → ℝ) (w : ℝ) :
    refit s₀ σ2 x y z w = linRegPostMean w s₀ σ2 x (fun i ↦ y i + z i) := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  simp only [refit, linRegPostMean, ← sum_div]
  rw [div_eq_div_iff (by positivity) hD.ne']
  field_simp
  ring

-- The total precision, the denominator of the refitted value.
private noncomputable def precision (s₀ σ2 : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀

-- The weights of the prior guess (`none`) and of the perturbations of the responses (`some i`).
private noncomputable def coef (s₀ σ2 : ℝ≥0) (x : Fin n → ℝ) (j : Option (Fin n)) : ℝ :=
  j.elim (1 / (s₀ * precision s₀ σ2 x)) fun i ↦ x i / (σ2 * precision s₀ σ2 x)

-- The refitted value is a constant plus a linear combination of the prior guess and of the
-- perturbations of the responses.
private lemma refit_eq_affine {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0)
    (x y z : Fin n → ℝ) (w : ℝ) :
    refit s₀ σ2 x y z w = (∑ j, coef s₀ σ2 x j * j.elim w z) +
      (∑ i, x i * y i / (σ2 : ℝ)) / precision s₀ σ2 x := by
  have hA : precision s₀ σ2 x ≠ 0 := (precision_pos hs₀ x).ne'
  have hs : (s₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs₀
  have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h1 : ∑ i, x i * (y i + z i) / (σ2 : ℝ) =
      ∑ i, x i * y i / (σ2 : ℝ) + ∑ i, x i * z i / (σ2 : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i, x i / (σ2 * precision s₀ σ2 x) * z i =
      (∑ i, x i * z i / (σ2 : ℝ)) / precision s₀ σ2 x := by
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by field_simp
  rw [Fintype.sum_option]
  simp only [coef, Option.elim]
  rw [h2]
  change (∑ i, x i * (y i + z i) / (σ2 : ℝ) + w / s₀) / precision s₀ σ2 x = _
  rw [h1]
  field_simp
  ring

-- The mean of the law of the refitted value is the posterior mean.
private lemma mean_eq {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (m₀ : ℝ)
    (x y : Fin n → ℝ) :
    (∑ j, coef s₀ σ2 x j * j.elim m₀ (fun _ ↦ 0)) +
        (∑ i, x i * y i / (σ2 : ℝ)) / precision s₀ σ2 x =
      linRegPostMean m₀ s₀ σ2 x y := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  rw [Fintype.sum_option]
  simp only [coef, precision, Option.elim, mul_zero, sum_const_zero, add_zero, linRegPostMean,
    ← sum_div]
  field_simp
  ring

-- The variance of the law of the refitted value is the posterior variance.
private lemma var_eq {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x : Fin n → ℝ) :
    ∑ j, NNReal.mk (coef s₀ σ2 x j ^ 2) (sq_nonneg _) * j.elim s₀ (fun _ ↦ σ2) =
      linRegPostVar s₀ σ2 x := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  apply NNReal.eq
  rw [coe_linRegPostVar, NNReal.coe_sum, Fintype.sum_option]
  simp only [coef, precision, Option.elim, NNReal.coe_mul, NNReal.coe_mk]
  have h : ∑ i, (x i / (σ2 * (∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀))) ^ 2 * (σ2 : ℝ) =
      (∑ i, x i ^ 2) / σ2 / (∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀) ^ 2 := by
    rw [sum_div, sum_div]
    exact sum_congr rfl fun i _ ↦ by field_simp
  rw [h, ← sum_div]
  field_simp
  ring

-- The variance with a fixed prior guess in closed form.
private lemma shrunk_var_eq {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x : Fin n → ℝ) :
    (linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀) =
      (s₀ : ℝ) ^ 2 * σ2 * (∑ i, x i ^ 2) / (σ2 + s₀ * ∑ i, x i ^ 2) ^ 2 := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  rw [coe_linRegPostVar]
  field_simp
  ring

-- The variance of the refitted value with a fixed prior guess.
private lemma fixed_var_eq {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x : Fin n → ℝ) :
    ∑ i, NNReal.mk (coef s₀ σ2 x (some i) ^ 2) (sq_nonneg _) * σ2 =
      ((linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀)).toNNReal := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  apply NNReal.eq
  rw [shrunk_var_eq hs₀ hσ, Real.coe_toNNReal _ (by positivity), NNReal.coe_sum]
  simp only [coef, precision, Option.elim, NNReal.coe_mul, NNReal.coe_mk]
  have h : ∑ i, (x i / (σ2 * (∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀))) ^ 2 * (σ2 : ℝ) =
      (∑ i, x i ^ 2) / σ2 / (∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀) ^ 2 := by
    rw [sum_div, sum_div]
    exact sum_congr rfl fun i _ ↦ by field_simp
  rw [h, ← sum_div]
  field_simp
  ring

-- An arm of largest score has the largest score (the same fact as a private lemma of the module
-- on Bernoulli Thompson sampling).
private lemma le_thompsonWinner {K : ℕ} [NeZero K] (q : Fin K → ℝ) (j : Fin K) :
    q j ≤ q (thompsonWinner q) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin K))) univ_nonempty q
  have hex : ∃ i : Fin K, (if ∀ j, q j ≤ q i then true else false) = true := by
    refine ⟨i, ite_eq_left fun j ↦ ?_⟩
    simpa only [hi] using (le_sup' q (mem_univ j))
  simp only [thompsonWinner, dite_eq_left hex]
  exact (show ∀ l, q l ≤ q hex.choose from by simpa using hex.choose_spec) j

/-- **For $s_0 > 0$ and $\sigma^2 > 0$ the refitted value is the only minimizer of the refit
objective and equals $(\sigma^2 w + s_0 \sum_i x_i (y_i + z_i))/(\sigma^2 + s_0 \sum_i x_i^2)$.**
Let $s_0 > 0$, $\sigma^2 > 0$, $x, y, z \in \mathbb{R}^n$ and $w \in \mathbb{R}$, let
$L(\theta) = \sum_i (y_i + z_i - x_i \theta)^2/\sigma^2 + (\theta - w)^2/s_0$, and let
$\tilde\theta = B/A$ with $A = \sum_i x_i^2/\sigma^2 + 1/s_0$ and
$B = \sum_i x_i (y_i + z_i)/\sigma^2 + w/s_0$.
A real number $\theta$ satisfies $L(\theta) \le L(\theta')$ for every real $\theta'$ exactly when
$\theta = \tilde\theta$, and
$\tilde\theta = (\sigma^2 w + s_0 \sum_i x_i (y_i + z_i))/(\sigma^2 + s_0 \sum_i x_i^2)$, the
formula of the posterior mean of Bayesian linear regression with prior mean $w$, prior variance
$s_0$, noise variance $\sigma^2$, inputs $x$ and responses $y_i + z_i$.

Source: derived here.
-/
theorem refit_unique_minimizer {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0)
    (x y z : Fin n → ℝ) (w : ℝ) :
    (∀ θ : ℝ, (∀ θ' : ℝ, refitLoss s₀ σ2 x y z w θ ≤ refitLoss s₀ σ2 x y z w θ') ↔
      θ = refit s₀ σ2 x y z w) ∧
    refit s₀ σ2 x y z w = linRegPostMean w s₀ σ2 x (fun i ↦ y i + z i) := by
  have hA := precision_pos (σ2 := σ2) hs₀ x
  set A := ∑ i, x i ^ 2 / (σ2 : ℝ) + 1 / s₀ with hAdef
  set B := ∑ i, x i * (y i + z i) / (σ2 : ℝ) + w / s₀ with hBdef
  have hfit : refit s₀ σ2 x y z w = B / A := rfl
  -- the objective is its value at the refitted value plus `A` times the squared distance to it
  have key : ∀ θ, refitLoss s₀ σ2 x y z w θ =
      refitLoss s₀ σ2 x y z w (B / A) + A * (θ - B / A) ^ 2 := fun θ ↦ by
    rw [refitLoss_eq, refitLoss_eq, ← hAdef, ← hBdef]
    field_simp
    ring
  refine ⟨fun θ ↦ ⟨fun h ↦ ?_, fun h θ' ↦ ?_⟩, ?_⟩
  · have h1 := h (B / A)
    rw [key θ] at h1
    have h2 : A * (θ - B / A) ^ 2 ≤ 0 := by linarith
    have h3 : (θ - B / A) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hA) (sq_nonneg _)
    rw [hfit]
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h3]
  · rw [h, hfit, key θ']
    nlinarith [sq_nonneg (θ' - B / A)]
  · exact refit_eq_linRegPostMean hs₀ hσ x y z w

/-- **If $s_0 > 0$, $\sigma^2 > 0$, and the prior guess $w$ and the perturbations
$z_1, \dots, z_n$ are independent with laws $N(m_0, s_0)$ and $N(0, \sigma^2)$, then for all inputs
$x$ and responses $y$ the refitted value has the normal law with the posterior mean and the
posterior variance of Bayesian linear regression, and for almost every $y$ this law is the
posterior law.** Let $P$ be a measure on a space $\Omega$, let $m_0 \in \mathbb{R}$, $s_0 > 0$,
$\sigma^2 > 0$ and $x \in \mathbb{R}^n$, and let $w, z_1, \dots, z_n$ be real random variables on
$\Omega$ that are independent under $P$ (independence includes $P(\Omega) = 1$), with $w$ of law
$N(m_0, s_0)$ and each $z_i$ of law $N(0, \sigma^2)$. For $y \in \mathbb{R}^n$ write
$\tilde\theta = B/A$ with $A = \sum_i x_i^2/\sigma^2 + 1/s_0$ and
$B = \sum_i x_i (y_i + z_i)/\sigma^2 + w/s_0$, and
$m = (\sigma^2 m_0 + s_0 \sum_i x_i y_i)/(\sigma^2 + s_0 \sum_i x_i^2)$ and
$v = s_0 \sigma^2/(\sigma^2 + s_0 \sum_i x_i^2)$. Then for every $y \in \mathbb{R}^n$ the law of
$\tilde\theta$ under $P$ is the normal law with mean $m$ and variance $v$. For Lebesgue-almost
every $y \in \mathbb{R}^n$ this law is the posterior law, given the responses $y$, of a weight
$\vartheta$ with prior law $N(m_0, s_0)$ and responses $y_1, \dots, y_n$ independent given
$\vartheta$ with laws $N(\vartheta x_i, \sigma^2)$.

Source: derived here, except that this posterior law is the normal law with mean $m$ and variance
$v$: C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §3.3.1–3.3.2, and
K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 11
(Bayesian linear regression) (not read; unverified); and except that for $s_0 = \sigma^2 = 1$,
$m_0 = 0$ and $y = 0$ the law of $\tilde\theta$, a linear combination $\sum_k a_k Z_k$ of
independent standard normal variables, is the normal law with mean $0$ and variance
$\sum_k a_k^2$: the additivity formula of Harrington, Ho and Meshkat, *A parameter-free model
comparison test using differential algebra*, Complexity 2019, Section 4.1, equation (4.1) of the
preprint arXiv:1603.09730v1 (not read; unverified).
-/
theorem refit_hasLaw_posterior {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x : Fin n → ℝ)
    {z : Fin n → Ω → ℝ} {w : Ω → ℝ} (hz : ∀ i, HasLaw (z i) (gaussianReal 0 σ2) P)
    (hw : HasLaw w (gaussianReal m₀ s₀) P)
    (hind : iIndepFun (fun j : Option (Fin n) ↦ j.elim w z) P) :
    (∀ y : Fin n → ℝ, HasLaw (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) (w ω))
      (gaussianReal (linRegPostMean m₀ s₀ σ2 x y) (linRegPostVar s₀ σ2 x)) P) ∧
    ∀ᵐ y, P.map (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) (w ω)) =
      ((linRegLikelihood σ2 x)†(gaussianReal m₀ s₀)) y := by
  have hlaw : ∀ y : Fin n → ℝ, HasLaw (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) (w ω))
      (gaussianReal (linRegPostMean m₀ s₀ σ2 x y) (linRegPostVar s₀ σ2 x)) P := by
    intro y
    have hξ : ∀ j : Option (Fin n), HasLaw (j.elim w z)
        (gaussianReal (j.elim m₀ fun _ ↦ 0) (j.elim s₀ fun _ ↦ σ2)) P := by
      rintro (_ | i)
      · exact hw
      · exact hz i
    have hsum := gaussianReal_add_const (hind.hasLaw_sum_mul_gaussianReal hξ (coef s₀ σ2 x))
      ((∑ i, x i * y i / (σ2 : ℝ)) / precision s₀ σ2 x)
    rw [mean_eq hs₀ hσ, var_eq hs₀ hσ] at hsum
    convert hsum using 1
    funext ω
    rw [refit_eq_affine hs₀ hσ x y (fun i ↦ z i ω) (w ω)]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    cases j <;> rfl
  refine ⟨hlaw, ?_⟩
  have : NeZero s₀ := ⟨hs₀⟩
  have : NeZero σ2 := ⟨hσ⟩
  filter_upwards [posterior_linRegLikelihood_gaussianReal m₀ (s₀ := s₀) (σ2 := σ2) x] with y hy
  rw [hy, (hlaw y).map_eq]

/-- **If $s_0 > 0$, $\sigma^2 > 0$, the prior guess is the prior mean $m_0$ and the perturbations
$z_1, \dots, z_n$ are independent with law $N(0, \sigma^2)$, then the refitted value has the normal
law with the posterior mean and the variance $v(1 - v/s_0)$, smaller than the posterior variance
$v$, and this variance is $0$, with the refitted value equal to $m_0$ with probability one,
exactly when all inputs are $0$.** Let $P$ be a measure on a space $\Omega$, let
$m_0 \in \mathbb{R}$, $s_0 > 0$, $\sigma^2 > 0$ and $x \in \mathbb{R}^n$, and let
$z_1, \dots, z_n$ be real random variables on $\Omega$ that are independent under $P$
(independence includes $P(\Omega) = 1$), each of law $N(0, \sigma^2)$. For $y \in \mathbb{R}^n$
write
$\tilde\theta = B/A$ with $A = \sum_i x_i^2/\sigma^2 + 1/s_0$ and
$B = \sum_i x_i (y_i + z_i)/\sigma^2 + m_0/s_0$, and
$m = (\sigma^2 m_0 + s_0 \sum_i x_i y_i)/(\sigma^2 + s_0 \sum_i x_i^2)$ and
$v = s_0 \sigma^2/(\sigma^2 + s_0 \sum_i x_i^2)$. Then:

1. for every $y$ the law of $\tilde\theta$ under $P$ is the normal law with mean $m$ and
   variance $v(1 - v/s_0)$;
2. $0 \le v(1 - v/s_0) < v$;
3. $v(1 - v/s_0) = 0$ exactly when $\sum_i x_i^2 = 0$;
4. if $\sum_i x_i^2 = 0$, then for every $y$ the law of $\tilde\theta$ is the point mass at
   $m_0$.

Source: derived here, except that for $\sigma^2 = 1$, $m_0 = 0$ and $y = 0$ the law of
$\tilde\theta$, a linear combination $\sum_k a_k Z_k$ of independent standard normal variables, is
the normal law with mean $0$ and variance $\sum_k a_k^2$: the additivity formula of Harrington, Ho
and Meshkat, *A parameter-free model comparison test using differential algebra*, Complexity
2019, Section 4.1, equation (4.1) of the preprint arXiv:1603.09730v1 (not read; unverified).
-/
theorem refit_fixed_prior_guess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (m₀ : ℝ) {s₀ σ2 : ℝ≥0} (hs₀ : s₀ ≠ 0) (hσ : σ2 ≠ 0) (x : Fin n → ℝ)
    {z : Fin n → Ω → ℝ} (hz : ∀ i, HasLaw (z i) (gaussianReal 0 σ2) P)
    (hind : iIndepFun z P) :
    (∀ y : Fin n → ℝ, HasLaw (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) m₀)
      (gaussianReal (linRegPostMean m₀ s₀ σ2 x y)
        ((linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀)).toNNReal) P) ∧
    0 ≤ (linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀) ∧
    (linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀) <
      linRegPostVar s₀ σ2 x ∧
    ((linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀) = 0 ↔
      ∑ i, x i ^ 2 = 0) ∧
    (∑ i, x i ^ 2 = 0 → ∀ y : Fin n → ℝ,
      HasLaw (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) m₀) (Measure.dirac m₀) P) := by
  have hs : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hx : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hD : (0 : ℝ) < σ2 + s₀ * ∑ i, x i ^ 2 := by positivity
  have hlaw : ∀ y : Fin n → ℝ, HasLaw (fun ω ↦ refit s₀ σ2 x y (fun i ↦ z i ω) m₀)
      (gaussianReal (linRegPostMean m₀ s₀ σ2 x y)
        ((linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀)).toNNReal) P := by
    intro y
    have hz' : ∀ i, HasLaw (z i) (gaussianReal ((fun _ : Fin n ↦ (0 : ℝ)) i)
        ((fun _ : Fin n ↦ σ2) i)) P := hz
    have hsum := gaussianReal_add_const
      (hind.hasLaw_sum_mul_gaussianReal hz' fun i ↦ coef s₀ σ2 x (some i))
      (coef s₀ σ2 x none * m₀ + (∑ i, x i * y i / (σ2 : ℝ)) / precision s₀ σ2 x)
    have hmean := mean_eq hs₀ hσ m₀ x y
    rw [Fintype.sum_option] at hmean
    simp only [Option.elim, mul_zero, sum_const_zero, add_zero] at hmean
    simp only [mul_zero, sum_const_zero, zero_add, ← add_assoc] at hsum
    rw [hmean, fixed_var_eq hs₀ hσ] at hsum
    convert hsum using 1
    funext ω
    rw [refit_eq_affine hs₀ hσ x y (fun i ↦ z i ω) m₀, Fintype.sum_option]
    simp only [Option.elim]
    ring
  have hclosed := shrunk_var_eq hs₀ hσ x
  refine ⟨hlaw, ?_, ?_, ?_, fun h0 y ↦ ?_⟩
  · rw [hclosed]
    positivity
  · have hV := coe_linRegPostVar s₀ σ2 x
    have hgap : (s₀ : ℝ) * σ2 / (σ2 + s₀ * ∑ i, x i ^ 2) -
        (s₀ : ℝ) ^ 2 * σ2 * (∑ i, x i ^ 2) / (σ2 + s₀ * ∑ i, x i ^ 2) ^ 2 =
        (s₀ : ℝ) * σ2 ^ 2 / (σ2 + s₀ * ∑ i, x i ^ 2) ^ 2 := by
      field_simp
      ring
    have hpos : 0 < (s₀ : ℝ) * σ2 ^ 2 / (σ2 + s₀ * ∑ i, x i ^ 2) ^ 2 := by positivity
    rw [hclosed, hV]
    linarith
  · rw [hclosed]
    constructor
    · intro h
      have hnum : (s₀ : ℝ) ^ 2 * σ2 * (∑ i, x i ^ 2) = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · exact h
        · exact absurd h (by positivity)
      have hc : (s₀ : ℝ) ^ 2 * σ2 ≠ 0 := by positivity
      exact (mul_eq_zero.1 hnum).resolve_left hc
    · intro h
      rw [h]
      simp
  · have hx0 : ∀ i, x i = 0 := fun i ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)).1 h0 i (mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hvar : ((linRegPostVar s₀ σ2 x : ℝ) * (1 - linRegPostVar s₀ σ2 x / s₀)).toNNReal = 0 := by
      rw [hclosed, h0]
      simp
    have hm : linRegPostMean m₀ s₀ σ2 x y = m₀ := by
      simp only [linRegPostMean, hx0, zero_mul, sum_const_zero, mul_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      field_simp
    have h := hlaw y
    rwa [hvar, hm, gaussianReal_zero_var] at h

/-- **For $K \ge 1$ arms with prior and noise variances $s_0(k) > 0$ and $\sigma^2(k) > 0$, prior
guesses of laws $N(m_0(k), s_0(k))$ and perturbations of laws $N(0, \sigma^2(k))$, independent
within each arm, and pairs (prior guess, perturbations) independent across arms, the vector of
refitted values has the product of the posterior laws as its law, two arms have equal refitted
values with probability $0$, and the arm of largest refitted value is arm $j$ with the
probability, under the product, that the value of arm $j$ exceeds the values of all other
arms.** Let $P$ be a measure on a space
$\Omega$ and $K \ge 1$. For each arm $k$ let $m_0(k) \in \mathbb{R}$, $s_0(k) > 0$,
$\sigma^2(k) > 0$ and $x_k, y_k \in \mathbb{R}^n$, and let $w_k, z_{k,1}, \dots, z_{k,n}$ be
real random variables on $\Omega$, independent under $P$ for each fixed $k$, with $w_k$ of law
$N(m_0(k), s_0(k))$ and each $z_{k,i}$ of law $N(0, \sigma^2(k))$, the pairs
$(w_k, (z_{k,i})_i)$ being independent under $P$ over $k$. Write
$S_k = \sum_i x_{k,i}^2$ and $T_k = \sum_i x_{k,i} y_{k,i}$. The refitted value of arm $k$ is
$\tilde\theta_k = B_k/A_k$, with $A_k = S_k/\sigma^2(k) + 1/s_0(k)$ and
$B_k = \sum_i x_{k,i} (y_{k,i} + z_{k,i})/\sigma^2(k) + w_k/s_0(k)$. Let $Q$ be the product over
the arms of the normal laws with means
$m_k = (\sigma^2(k) m_0(k) + s_0(k) T_k)/(\sigma^2(k) + s_0(k) S_k)$ and variances
$v_k = s_0(k) \sigma^2(k)/(\sigma^2(k) + s_0(k) S_k)$. Then the law of
$(\tilde\theta_1, \dots, \tilde\theta_K)$ under $P$ is $Q$, the probability under $P$ that
$\tilde\theta_k = \tilde\theta_l$ for some arms $k \ne l$ is $0$, and, for an arm of largest
refitted value chosen among tied arms by a fixed rule, the probability under $P$ that it is arm
$j$ equals $Q(\{q \in \mathbb{R}^K : q_k < q_j \text{ for all } k \ne j\})$.

Source: derived here. Background: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for
Thompson Sampling*, J. ACM 64(5), 2017 (not read; unverified).
-/
theorem refit_thompson_sampling {K : ℕ} [NeZero K] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m₀ : Fin K → ℝ) {s₀ σ2 : Fin K → ℝ≥0} (hs₀ : ∀ k, s₀ k ≠ 0)
    (hσ : ∀ k, σ2 k ≠ 0) (x y : Fin K → Fin n → ℝ) {z : Fin K → Fin n → Ω → ℝ}
    {w : Fin K → Ω → ℝ} (hz : ∀ k i, HasLaw (z k i) (gaussianReal 0 (σ2 k)) P)
    (hw : ∀ k, HasLaw (w k) (gaussianReal (m₀ k) (s₀ k)) P)
    (hwithin : ∀ k, iIndepFun (fun j : Option (Fin n) ↦ j.elim (w k) (z k)) P)
    (hacross : iIndepFun (fun k ω ↦ (w k ω, fun i ↦ z k i ω)) P) :
    let θ : Ω → Fin K → ℝ := fun ω k ↦ refit (s₀ k) (σ2 k) (x k) (y k) (fun i ↦ z k i ω) (w k ω)
    let Q : Measure (Fin K → ℝ) := Measure.pi fun k ↦
      gaussianReal (linRegPostMean (m₀ k) (s₀ k) (σ2 k) (x k) (y k))
        (linRegPostVar (s₀ k) (σ2 k) (x k))
    HasLaw θ Q P ∧ P {ω | ∃ k l, k ≠ l ∧ θ ω k = θ ω l} = 0 ∧
      ∀ j, P {ω | thompsonWinner (θ ω) = j} = Q {q | ∀ k, k ≠ j → q k < q j} := by
  intro θ Q
  let μ (k : Fin K) : Measure ℝ := gaussianReal (linRegPostMean (m₀ k) (s₀ k) (σ2 k) (x k) (y k))
    (linRegPostVar (s₀ k) (σ2 k) (x k))
  have hlaw (k : Fin K) : HasLaw (fun ω ↦ θ ω k) (μ k) P :=
    (refit_hasLaw_posterior (m₀ k) (hs₀ k) (hσ k) (x k) (hz k) (hw k) (hwithin k)).1 (y k)
  -- the refitted values of the arms are independent
  have hmeas (k : Fin K) :
      Measurable fun p : ℝ × (Fin n → ℝ) ↦ refit (s₀ k) (σ2 k) (x k) (y k) p.2 p.1 := by
    unfold refit
    fun_prop
  have hθind : iIndepFun (fun k ω ↦ θ ω k) P :=
    hacross.comp (fun k p ↦ refit (s₀ k) (σ2 k) (x k) (y k) p.2 p.1) hmeas
  have hθm : AEMeasurable θ P := AEMeasurable.of_eval fun k ↦ (hlaw k).aemeasurable
  have hmap : P.map θ = Q := by
    rw [show θ = fun ω k ↦ θ ω k from rfl,
      hθind.map_fun_eq_pi_map fun k ↦ (hlaw k).aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ (hlaw k).map_eq)
  -- under the product of the posteriors, distinct arms have distinct values almost surely
  let (k : Fin K) : NullSingletonClass (μ k) :=
    nullSingletonClass_gaussianReal (linRegPostVar_ne_zero (hs₀ k) (hσ k) (x k))
  have hind : iIndepFun (fun k (q : Fin K → ℝ) ↦ q k) Q :=
    iIndepFun_pi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ aemeasurable_id
  have hpair (k l : Fin K) (hkl : k ≠ l) : ∀ᵐ q ∂Q, q k ≠ q l := by
    rw [ae_iff]
    have hm := (hind.indepFun hkl).map_prod_eq_prod_map_map
      (measurable_pi_apply k).aemeasurable (measurable_pi_apply l).aemeasurable
    rw [(measurePreserving_eval μ k).map_eq, (measurePreserving_eval μ l).map_eq] at hm
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
    have h0 := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {p | p.1 = p.2}) hm
    rw [Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply l)) hD,
      Measure.prod_apply hD] at h0
    simpa [Set.preimage, not_not] using h0
  have hinj : ∀ᵐ q ∂Q, Function.Injective q := by
    change ∀ᵐ q ∂Q, ∀ ⦃k l⦄, q k = q l → k = l
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ ?_
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun _ _ ↦ hkl
    · filter_upwards [hpair k l hkl] with q hq h using (hq h).elim
  have hS : MeasurableSet {q : Fin K → ℝ | ∃ k l, k ≠ l ∧ q k = q l} :=
    measurableSet_setOfPred.mpr (Measurable.exists fun k ↦ Measurable.exists fun l ↦
      measurable_const.and (measurableSet_setOfPred.mp
        (measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply l))))
  refine ⟨⟨hθm, hmap⟩, ?_, fun j ↦ ?_⟩
  · change P (θ ⁻¹' {q | ∃ k l, k ≠ l ∧ q k = q l}) = 0
    rw [← Measure.map_apply_of_aemeasurable hθm hS, hmap, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hinj] with q hq
    rintro ⟨k, l, hkl, he⟩
    exact hkl (hq he)
  · change P (θ ⁻¹' (thompsonWinner ⁻¹' {j})) = _
    rw [← Measure.map_apply_of_aemeasurable hθm
      (measurable_thompsonWinner (measurableSet_singleton j)), hmap]
    apply measure_congr
    filter_upwards [hinj] with q hq
    change thompsonWinner q = j ↔ ∀ k, k ≠ j → q k < q j
    constructor
    · rintro rfl k hk
      exact lt_of_le_of_ne (le_thompsonWinner q k) fun he ↦ hk (hq he)
    · intro hj
      by_contra hne
      exact (hj _ hne).not_ge (le_thompsonWinner q j)

end Cslib.MachineLearning.Bandit.RefitOnNoisyRewards
