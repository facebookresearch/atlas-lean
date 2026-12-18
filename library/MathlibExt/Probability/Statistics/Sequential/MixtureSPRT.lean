/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.EValues
public import MathlibExt.Probability.Statistics.Sequential.ExponentialMixture
public import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast

/-!
# The mixture sequential probability ratio test for a paired Gaussian A/B test

In the two-stream normal A/B test of R. Johari, L. Pekelis and D. Walsh, observations arrive in
pairs $(X_n, Y_n)$, $n \ge 1$, of a control observation $X_n \sim N(\mu_0, v)$ and a treatment
observation $Y_n \sim N(\mu_1, v)$, all independent, with a known common variance $v > 0$ and
unknown means. The mixture sequential probability ratio test (mSPRT) of the null hypothesis
$\theta = \mu_1 - \mu_0 = 0$ compares the mixture, over a distribution $H$ of effects
$\theta$, of the likelihood ratios of the pairs with a threshold, and reports a running
p-value.

## Main definitions

* `pairedContrastLR v θ w`: the likelihood ratio $f_\theta(w)/f_0(w)$ of a pair $w = (x, y)$,
  where $f_\theta$ is the density of $N(\theta, 2v)$ at the difference $y - x$.
* `pairedMixtureLR v H n`: the mixture likelihood ratio
  $\Lambda_n = \int \prod_{i \le n} f_\theta(w_i)/f_0(w_i)\, dH(\theta)$ of the first $n$ pairs.
* `runningPValue Λ n`: the running p-value $1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$.

## Main statements

* `gaussianPDFReal_mul_div_eq_pairedContrastLR`: with the means $\mu \mp \theta/2$, the ratio of
  the product of the two normal densities of a pair to its value at $\theta = 0$ is
  $f_\theta/f_0$, whatever the common mean $\mu$.
* `pairedMixtureLR_eq_integral_map`: $\Lambda_n$ is a mixture of the exponential tilts
  $\exp(d S_n - n d^2/2)$ of the sum $S_n$ of the standardized differences.
* `runningPValue_le_iff`: $p_n \le \alpha$ exactly when the mSPRT at level $\alpha$ has stopped
  by time $n$.
* `measure_exists_runningPValue_le`: the running p-value of an e-process crosses $\alpha$ with
  probability at most $\alpha$.
* `isTestSupermartingale_pairedMixtureLR`: under the null law of the pairs with a common mean
  (`pairedGaussianNullLaw`), $(\Lambda_n)$ is a test supermartingale for every probability
  measure $H$.
* `measure_exists_runningPValue_pairedMixtureLR_le`,
  `measureReal_exists_runningPValue_pairedMixtureLR_le`: under that null law, for every common
  mean, the running p-value is ever at most $\alpha$ with probability at most $\alpha$.
* `isValidPValue_runningPValue_pairedMixtureLR_at`: at every random time with finite values the
  running p-value is a valid p-value.
* `stronglyAdapted_runningPValue_pairedMixtureLR`: the running p-value at time $n$ is a
  measurable function of the first $n$ pairs.

## References

* R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous Monitoring
  of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135
  (published online 10 August 2021).
* The copy read, whose numbering and pages are used in this module, is the three-author preprint:
  R. Johari, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous Monitoring of A/B
  Tests*, arXiv preprint arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
  <http://arxiv.org/pdf/1512.04922v3.pdf>, with pages of this v3 PDF: Section 3, equation (1)
  and the definition after it, p. 12; Section 4, Definition 1, equation (3) and Theorem 1, p. 13,
  and the remark after the proof of Theorem 1, p. 14; Section 5.2, equations (7)–(9), p. 18.
  Section 6.1 (the two-stream normal model) is read in the unpaginated official arXiv HTML
  rendering <https://arxiv.org/html/1512.04922>.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### The likelihood ratio of a pair -/

/-- **Likelihood ratio of a pair in the paired Gaussian A/B model.** For a variance $v > 0$, an
effect $\theta \in \mathbb{R}$ and a pair $w = (x, y)$ of a control observation $x$ and a
treatment observation $y$, let

$$f_\theta(w) = \frac{1}{\sqrt{4 \pi v}} \exp\Big(-\frac{(y - x - \theta)^2}{4 v}\Big)$$

be the density of the normal law $N(\theta, 2v)$ at the difference $y - x$. The likelihood ratio
of the pair is $f_\theta(w)/f_0(w)$.

In Lean, $f_\theta$ is `gaussianPDFReal θ (2 * v)` evaluated at `w.2 - w.1`; for $v = 0$ both
densities vanish and the ratio is $0 / 0 = 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering is used here, is the three-author preprint R. Johari, L. Pekelis and
D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf>: Section 6.1 of the unpaginated official arXiv HTML
rendering <https://arxiv.org/html/1512.04922> (the one-parameter family
$f_\theta(w) \propto \phi\big((y - x - \theta)/(\sigma\sqrt 2)\big)$, $\sigma^2 = v$, of the law of
a pair with the mean $(\mu_0 + \mu_1)/2$ held fixed). -/
noncomputable def pairedContrastLR (v : ℝ≥0) (θ : ℝ) (w : ℝ × ℝ) : ℝ :=
  gaussianPDFReal θ (2 * v) (w.2 - w.1) / gaussianPDFReal 0 (2 * v) (w.2 - w.1)

private theorem coe_two_mul (v : ℝ≥0) : ((2 * v : ℝ≥0) : ℝ) = 2 * (v : ℝ) := by
  push_cast; ring

private theorem sq_sqrt_two_mul (v : ℝ≥0) : √(2 * (v : ℝ)) ^ 2 = 2 * (v : ℝ) :=
  Real.sq_sqrt (by positivity)

/-- **The likelihood ratio of a pair in standardized form.** For $v > 0$, $\theta \in \mathbb{R}$
and $w = (x, y)$, let $d = \theta / \sqrt{2v}$ be the standardized effect and
$D = (y - x)/\sqrt{2v}$ the standardized difference. Then the likelihood ratio
(`pairedContrastLR`) is $f_\theta(w)/f_0(w) = \exp(d D - d^2/2)$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering is used here, is the three-author preprint R. Johari, L. Pekelis and
D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf>: Section 6.1 of the unpaginated official arXiv HTML
rendering <https://arxiv.org/html/1512.04922> (the family
$f_\theta(w) \propto \phi\big((y - x - \theta)/(\sigma\sqrt 2)\big)$); the source does not write the
ratio in this form. -/
theorem pairedContrastLR_eq_exp {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) (w : ℝ × ℝ) :
    pairedContrastLR v θ w = exp (θ / √(2 * (v : ℝ)) * ((w.2 - w.1) / √(2 * (v : ℝ))) -
      (θ / √(2 * (v : ℝ))) ^ 2 / 2) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hv0 : (v : ℝ) ≠ 0 := hv'.ne'
  have hc : (√(2 * π * ((2 * v : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by
    rw [coe_two_mul]; positivity
  simp only [pairedContrastLR, gaussianPDFReal]
  rw [mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_pow, sq_sqrt_two_mul,
    coe_two_mul]
  field_simp
  ring

/-- **Nuisance cancellation for the two Gaussian factors.** Let $v > 0$ and let
$\mu, \theta \in \mathbb{R}$. If the control observation $x$ has the normal density with mean
$\mu - \theta/2$ and the treatment observation $y$ the normal density with mean $\mu + \theta/2$,
both with variance $v$, then the ratio of their product density at $(x, y)$ to the product density
with both means equal to $\mu$ is the likelihood ratio of the pair (`pairedContrastLR`),
$f_\theta(x, y)/f_0(x, y)$, whatever the common mean $\mu$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering is used here, is the three-author preprint R. Johari, L. Pekelis and
D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf>: Section 6.1 of the unpaginated official arXiv HTML
rendering <https://arxiv.org/html/1512.04922> (states that, with $\mu = (\mu_0 + \mu_1)/2$ fixed
arbitrarily, the law of a pair is the one-parameter family $f_\theta$ in $\theta = \mu_1 - \mu_0$);
it is proved here as an identity of the two normal densities, with the means $\mu \mp \theta/2$. -/
theorem gaussianPDFReal_mul_div_eq_pairedContrastLR {v : ℝ≥0} (hv : v ≠ 0) (μ θ x y : ℝ) :
    gaussianPDFReal (μ - θ / 2) v x * gaussianPDFReal (μ + θ / 2) v y /
        (gaussianPDFReal μ v x * gaussianPDFReal μ v y) =
      pairedContrastLR v θ (x, y) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hv0 : (v : ℝ) ≠ 0 := hv'.ne'
  rw [pairedContrastLR_eq_exp hv]
  dsimp only
  simp only [gaussianPDFReal]
  have hc : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  have key : ∀ a b a₀ b₀ : ℝ,
      (√(2 * π * (v : ℝ)))⁻¹ * exp a * ((√(2 * π * (v : ℝ)))⁻¹ * exp b) /
        ((√(2 * π * (v : ℝ)))⁻¹ * exp a₀ * ((√(2 * π * (v : ℝ)))⁻¹ * exp b₀)) =
          exp (a + b - (a₀ + b₀)) := by
    intro a b a₀ b₀
    rw [exp_sub, exp_add, exp_add]
    have h₁ : (√(2 * π * (v : ℝ)))⁻¹ * exp a * ((√(2 * π * (v : ℝ)))⁻¹ * exp b) =
        ((√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹) * (exp a * exp b) := by ring
    have h₂ : (√(2 * π * (v : ℝ)))⁻¹ * exp a₀ * ((√(2 * π * (v : ℝ)))⁻¹ * exp b₀) =
        ((√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹) * (exp a₀ * exp b₀) := by ring
    rw [h₁, h₂, mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  rw [key]
  congr 1
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_pow, sq_sqrt_two_mul]
  field_simp
  ring

/-! ### The mixture likelihood ratio -/

/-- **Mixture likelihood ratio of the paired Gaussian A/B test.** For a variance $v > 0$, a mixing
distribution $H$ over the effect $\theta$, a horizon $n \ge 0$ and pairs
$w_1, w_2, \ldots$, the mixture likelihood ratio of the first $n$ pairs is

$$\Lambda_n = \int \prod_{i=1}^{n} \frac{f_\theta(w_i)}{f_0(w_i)} \, dH(\theta).$$

Here $f_\theta(w)/f_0(w)$ is the likelihood ratio of a pair (`pairedContrastLR`). For $n = 0$
the product is $1$ and $\Lambda_0 = H(\mathbb{R})$.

In Lean, pairs are indexed from $0$: `ω i` is the pair $w_{i+1}$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 5.2, equation (7), p. 18
(the mixture likelihood ratio $\int (f_\theta(s_n)/f_{\theta_0}(s_n))^n \, dH(\theta)$ of a
one-parameter exponential family, written through the sample mean $s_n$, for a mixing distribution
with an everywhere continuous positive density), and Section 6.1 of the unpaginated official arXiv
HTML rendering <https://arxiv.org/html/1512.04922> (applies it to the pairs); it is defined here
through the product of the ratios of the pairs, for every measure $H$. -/
noncomputable def pairedMixtureLR (v : ℝ≥0) (H : Measure ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  ∫ θ, ∏ i ∈ range n, pairedContrastLR v θ (ω i) ∂H

/-- **The likelihood ratio of the first $n$ pairs.** For a variance $v > 0$, an effect
$\theta \in \mathbb{R}$, a horizon $n \ge 0$ and pairs $w_i = (x_i, y_i)$, let
$d = \theta/\sqrt{2v}$ be the standardized effect and $S_n = \sum_{i=1}^{n} (y_i - x_i)/\sqrt{2v}$
the sum of the first $n$ standardized differences. Then the product of the likelihood ratios of
the first $n$ pairs (`pairedContrastLR`) is
$\prod_{i=1}^{n} f_\theta(w_i)/f_0(w_i) = \exp(d S_n - n d^2/2)$.

In Lean, `ω i` is the pair $w_{i+1}$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 5.2, p. 18 (the likelihood
ratio $(f_\theta(s_n)/f_{\theta_0}(s_n))^n$ of $\theta$ against $\theta_0$ for a one-parameter
exponential family), and Section 6.1 of the unpaginated official arXiv HTML rendering
<https://arxiv.org/html/1512.04922> (the family of the pairs); the source does not state this form.
-/
theorem prod_pairedContrastLR {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    ∏ i ∈ range n, pairedContrastLR v θ (ω i) =
      exp (θ / √(2 * (v : ℝ)) * ∑ i ∈ range n, ((ω i).2 - (ω i).1) / √(2 * (v : ℝ)) -
        (θ / √(2 * (v : ℝ))) ^ 2 * n / 2) := by
  simp_rw [pairedContrastLR_eq_exp hv]
  rw [← exp_sum, sum_sub_distrib, mul_sum, sum_const, card_range, nsmul_eq_mul]
  congr 1
  ring

/-- **The mixture likelihood ratio as a mixture of exponential tilts.** For a variance $v > 0$,
a measure $H$ on $\mathbb{R}$, a horizon $n \ge 0$ and pairs $w_i = (x_i, y_i)$, the mixture
likelihood ratio (`pairedMixtureLR`) of the first $n$ pairs is
$\Lambda_n = \int \exp(d S_n - n d^2/2) \, dH'(d)$, where $H'$ is the image of $H$ under
$\theta \mapsto \theta/\sqrt{2v}$ and $S_n = \sum_{i=1}^{n} (y_i - x_i)/\sqrt{2v}$ is the sum of
the first $n$ standardized differences.

In Lean, `ω i` is the pair $w_{i+1}$ and $H'$ is `H.map fun θ ↦ θ / √(2 * v)`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 5.2, equation (7), p. 18
(the mixture likelihood ratio), and Section 6.1 of the unpaginated official arXiv HTML rendering
<https://arxiv.org/html/1512.04922>; the source does not state this form. -/
theorem pairedMixtureLR_eq_integral_map {v : ℝ≥0} (hv : v ≠ 0) (H : Measure ℝ) (n : ℕ)
    (ω : ℕ → ℝ × ℝ) :
    pairedMixtureLR v H n ω =
      ∫ d, exp (d * ∑ i ∈ range n, ((ω i).2 - (ω i).1) / √(2 * (v : ℝ)) - d ^ 2 * n / 2)
        ∂(H.map fun θ ↦ θ / √(2 * (v : ℝ))) := by
  rw [integral_map (by fun_prop : Measurable fun θ : ℝ ↦ θ / √(2 * (v : ℝ))).aemeasurable]
  · simp_rw [pairedMixtureLR, prod_pairedContrastLR hv]
  · fun_prop

/-! ### The running p-value -/

/-- **Running p-value of the mSPRT.** For a real process $(\Lambda_n)_{n \ge 1}$, the running
p-value at time $n \ge 0$ is

$$p_n = \frac{1}{\max\{1, \Lambda_1, \dots, \Lambda_n\}}.$$

In particular $p_0 = 1$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, Theorem 1(1), p. 13 (the
p-value $p_n = \inf\{\alpha : T(\alpha) \le n, \delta(\alpha) = 1\}$ of a sequential test), and
Section 5.2, equations (8)–(9), p. 18 (the mSPRT
$T(\alpha) = \inf\{n : \Lambda_n \ge \alpha^{-1}\}$); the source does not write this closed form. -/
noncomputable def runningPValue {Ω : Type*} (Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((Icc 1 n).fold max 1 fun s ↦ Λ s ω)⁻¹

private theorem one_le_fold_max {Ω : Type*} (Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    1 ≤ (Icc 1 n).fold max 1 fun s ↦ Λ s ω :=
  (le_fold_max _).2 (Or.inl le_rfl)

/-- **The running p-value is positive.** For every real process $(\Lambda_n)_{n \ge 1}$ and every
time $n \ge 0$, the running p-value $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$
(`runningPValue`) satisfies $p_n > 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 3, p. 12 (takes p-values to
be $[0, 1]$-valued); the source does not state positivity. -/
theorem runningPValue_pos {Ω : Type*} (Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 < runningPValue Λ n ω :=
  inv_pos.2 (one_pos.trans_le (one_le_fold_max Λ n ω))

/-- **The running p-value is at most one.** For every real process $(\Lambda_n)_{n \ge 1}$ and
every time $n \ge 0$, the running p-value $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$
(`runningPValue`) satisfies $p_n \le 1$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 3, p. 12 (takes p-values to
be $[0, 1]$-valued); the source does not state it for this closed form. -/
theorem runningPValue_le_one {Ω : Type*} (Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningPValue Λ n ω ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_fold_max Λ n ω)

/-- **The running p-value crosses $\alpha$ exactly when the mSPRT stops.** For a real process
$(\Lambda_n)_{n \ge 1}$, a time $n \ge 0$ and $\alpha \in (0, 1)$, the running p-value
$p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ (`runningPValue`) satisfies $p_n \le \alpha$
if and only if $\Lambda_s \ge 1/\alpha$ for some $1 \le s \le n$, that is, if and only if the
mSPRT at level $\alpha$, which stops at the first $s \ge 1$ with $\Lambda_s \ge 1/\alpha$, has
stopped by time $n$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, Theorem 1, p. 13, and
Section 5.2, equations (8)–(9), p. 18; the source does not state this equivalence. -/
theorem runningPValue_le_iff {Ω : Type*} (Λ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    runningPValue Λ n ω ≤ α ↔ ∃ s ∈ Icc 1 n, α⁻¹ ≤ Λ s ω := by
  have hpos : 0 < (Icc 1 n).fold max 1 fun s ↦ Λ s ω :=
    one_pos.trans_le (one_le_fold_max Λ n ω)
  rw [runningPValue, inv_le_comm₀ hpos hα0, le_fold_max]
  have : ¬ α⁻¹ ≤ 1 := not_le.2 ((one_lt_inv₀ hα0).2 hα1)
  simp [this]

/-- **The running p-value is nonincreasing.** For every real process $(\Lambda_n)_{n \ge 1}$ and
every outcome, the running p-value $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$
(`runningPValue`) is nonincreasing in $n$: $p_n \le p_m$ for $m \le n$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, the remark after the
proof of Theorem 1, p. 14 (states that the p-value of Theorem 1(1) is almost surely monotonically
non-increasing in $n$). -/
theorem runningPValue_antitone {Ω : Type*} (Λ : ℕ → Ω → ℝ) (ω : Ω) :
    Antitone fun n ↦ runningPValue Λ n ω := by
  intro m n hmn
  dsimp only [runningPValue]
  refine inv_anti₀ (one_pos.trans_le (one_le_fold_max Λ m ω)) ?_
  refine (fold_max_le _).2 ⟨(le_fold_max _).2 (Or.inl le_rfl), fun s hs ↦ ?_⟩
  exact (le_fold_max _).2 (Or.inr ⟨s, Icc_subset_Icc_right hmn hs, le_rfl⟩)

/- The running maximum `max 1 (max_{s ∈ S} f s)` of finitely many measurable functions is
measurable. -/
private theorem measurable_fold_max {Ω : Type*} {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ}
    (S : Finset ℕ) (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable fun ω ↦ S.fold max 1 fun i ↦ f i ω := by
  induction S using Finset.induction_on with
  | empty => simp only [fold_empty]; exact measurable_const
  | @insert a S ha ih =>
    simp only [fold_insert ha]
    exact (hf a (mem_insert_self a S)).max (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **The running p-value of an adapted process is adapted.** Let $(\mathcal{G}_n)_{n \ge 0}$
be a filtration and $(\Lambda_n)_{n \ge 0}$ a real process with each $\Lambda_n$
$\mathcal{G}_n$-measurable (`StronglyAdapted`). Then each running p-value
$p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ (`runningPValue`) is $\mathcal{G}_n$-measurable.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 3, p. 12 (requires a fixed
horizon p-value at time $n$ to be $\mathcal{F}_n$-measurable); the source does not state it for this
closed form. -/
theorem stronglyAdapted_runningPValue {Ω : Type*} {m0 : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ m0} {Λ : ℕ → Ω → ℝ} (hΛ : StronglyAdapted 𝒢 Λ) :
    StronglyAdapted 𝒢 (runningPValue Λ) := by
  intro n
  have h : Measurable[𝒢 n] fun ω ↦ (Icc 1 n).fold max 1 fun s ↦ Λ s ω :=
    measurable_fold_max (m := 𝒢 n) (Icc 1 n) fun s hs ↦
      ((hΛ s).mono (𝒢.mono (mem_Icc.1 hs).2)).measurable
  exact h.inv.stronglyMeasurable

open MathlibExt.Probability.Statistics.MultipleTesting in
/-- **Type I error of the running p-value of an e-process.** Let $(\Lambda_n)_{n \ge 0}$ be an
e-process for a filtration under a probability measure $P$: a nonnegative adapted process whose
value at every bounded stopping time has expectation at most $1$ (`IsEProcess`). Let
$p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ be its running p-value (`runningPValue`).
Then for every real $\alpha$,

$$P(\exists n \ge 0,\ p_n \le \alpha) \le \max\{\alpha, 0\}.$$

In Lean, the bound is `ENNReal.ofReal α`, which is $0$ for $\alpha < 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, Theorem 1(1), p. 13 (the
p-value of a sequential test is always valid), and Section 5.2, equations (8)–(9) and the type I
error statement after them, p. 18 (the mSPRT); the source does not state this version for
e-processes. -/
theorem measure_exists_runningPValue_le {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℕ m0} {Λ : ℕ → Ω → ℝ}
    (hΛ : IsEProcess P 𝒢 Λ) (α : ℝ) :
    P {ω | ∃ n, runningPValue Λ n ω ≤ α} ≤ ENNReal.ofReal α := by
  rcases le_or_gt 1 α with h1 | h1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h1)
  rcases le_or_gt α 0 with h0 | h0
  · have : {ω | ∃ n, runningPValue Λ n ω ≤ α} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      exact fun n ↦ h0.trans_lt (runningPValue_pos Λ n ω)
    rw [this, measure_empty]
    exact bot_le
  calc P {ω | ∃ n, runningPValue Λ n ω ≤ α} ≤ P {ω | ∃ n, α⁻¹ ≤ Λ n ω} := by
        refine measure_mono ?_
        rintro ω ⟨n, hn⟩
        obtain ⟨s, -, hs⟩ := (runningPValue_le_iff Λ n ω h0 h1).1 hn
        exact ⟨s, hs⟩
    _ ≤ ENNReal.ofReal α⁻¹⁻¹ := hΛ.measure_exists_ge_le (inv_pos.2 h0)
    _ = ENNReal.ofReal α := by rw [inv_inv]

open MathlibExt.Probability.Statistics.MultipleTesting in
/-- **The running p-value of an e-process at any random time is valid.** Let $(\Lambda_n)_{n \ge 0}$
be an e-process under a probability measure $P$ (`IsEProcess`), let
$p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ be its running p-value (`runningPValue`), and
let $T$ be any map with values in $\mathbb{N}$, not necessarily a stopping time or measurable.
Then for every $\alpha \in [0, 1]$ the set of outcomes $\omega$ with
$p_{T(\omega)}(\omega) \le \alpha$ has outer measure at most $\alpha$ (`IsValidPValue`). No
measurability of $p_T$ is claimed.

The time $T$ takes finite values; infinite times are not covered.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, Definition 1 and equation
(3), p. 13 (always valid p-values, defined through stopping times that may be infinite), and Theorem
1(1), p. 13; the source does not state this version for e-processes or for random times that are not
stopping times. -/
theorem isValidPValue_runningPValue_at {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℕ m0} {Λ : ℕ → Ω → ℝ}
    (hΛ : IsEProcess P 𝒢 Λ) (T : Ω → ℕ) :
    IsValidPValue P fun ω ↦ runningPValue Λ (T ω) ω := by
  intro α _
  refine (measure_mono ?_).trans (measure_exists_runningPValue_le hΛ α)
  intro ω hω
  exact ⟨T ω, hω⟩

/-! ### Type I error under the paired Gaussian null -/

open MathlibExt.Probability.Statistics.MultipleTesting in
/-- **The mixture likelihood ratio is a test supermartingale under the null.** Let $v > 0$ and
$\mu \in \mathbb{R}$, and let the pairs $(X_n, Y_n)$, $n \ge 1$, be independent, with $X_n$ and
$Y_n$ independent normal with mean $\mu$ and variance $v$ (`pairedGaussianNullLaw`), and let
$\mathcal{F}_n = \sigma((X_1, Y_1), \dots, (X_n, Y_n))$ (`observationFiltration`). For every
probability measure $H$ on $\mathbb{R}$, the mixture likelihood ratio
$\Lambda_n = \int \prod_{i=1}^{n} f_\theta(X_i, Y_i)/f_0(X_i, Y_i)\, dH(\theta)$
(`pairedMixtureLR`), where $f_\theta(x, y)$ is the density of $N(\theta, 2v)$ at $y - x$, is a
nonnegative supermartingale for $(\mathcal{F}_n)$ with $\mathbb{E}[\Lambda_0] \le 1$
(`IsTestSupermartingale`).

In Lean, the pairs are the coordinates of `ω : ℕ → ℝ × ℝ`, `ω i` being $(X_{i+1}, Y_{i+1})$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 5.2, p. 18 (the threshold
$\alpha^{-1}$ controls the type I error "via standard martingale techniques"), and Section 6.1 of
the unpaginated official arXiv HTML rendering <https://arxiv.org/html/1512.04922> (the two-stream
normal model and the filtration of the pairs); the source does not state the supermartingale
property. -/
theorem isTestSupermartingale_pairedMixtureLR (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (H : Measure ℝ)
    [IsProbabilityMeasure H] :
    IsTestSupermartingale (pairedGaussianNullLaw μ v) (observationFiltration (ℝ × ℝ))
      (pairedMixtureLR v H) := by
  have heq : pairedMixtureLR v H = fun (n : ℕ) ω ↦
      expTiltMixture (H.map fun θ ↦ θ / √(2 * (v : ℝ))) n
        (∑ i ∈ range n, standardizedPairedContrast v (i + 1) ω) := by
    funext n ω
    rw [pairedMixtureLR_eq_integral_map hv]
    simp only [expTiltMixture, standardizedPairedContrast]
  refine ⟨?_, fun n ω ↦ ?_, ?_⟩
  · rw [heq]
    exact supermartingale_expTiltMixture _ (stronglyAdapted_standardizedPairedContrast v)
      (hasCondSubgaussianMGF_standardizedPairedContrast μ v)
  · unfold pairedMixtureLR pairedContrastLR
    exact integral_nonneg fun θ ↦ prod_nonneg fun i _ ↦
      div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  · simp [pairedMixtureLR]

/-- **The paired Gaussian mSPRT p-value is observable.** Let $v > 0$ and let $H$ be a probability
measure on $\mathbb{R}$. The running p-value $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$
(`runningPValue`) of the mixture likelihood ratio
$\Lambda_n = \int \prod_{i=1}^{n} f_\theta(w_i)/f_0(w_i)\, dH(\theta)$ (`pairedMixtureLR`) is
adapted to the filtration of the pairs: $p_n$ is a measurable function of the first $n$ pairs
$w_1, \dots, w_n$ (`observationFiltration`).

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 3, equation (1) and the
definition after it, p. 12 (a fixed horizon p-value at time $n$ is a $[0, 1]$-valued,
$\mathcal{F}_n$-measurable random variable satisfying (1)), and Section 6.1 of the unpaginated
official arXiv HTML rendering <https://arxiv.org/html/1512.04922> (the filtration generated by the
pairs); the source does not state this measurability. -/
theorem stronglyAdapted_runningPValue_pairedMixtureLR {v : ℝ≥0} (hv : v ≠ 0) (H : Measure ℝ)
    [IsProbabilityMeasure H] :
    StronglyAdapted (observationFiltration (ℝ × ℝ)) (runningPValue (pairedMixtureLR v H)) :=
  stronglyAdapted_runningPValue
    (isTestSupermartingale_pairedMixtureLR 0 hv H).supermartingale.stronglyAdapted

/-- **Always valid p-value of the paired Gaussian mSPRT.** Let $v > 0$ and $\mu \in \mathbb{R}$,
and let the pairs $(X_n, Y_n)$, $n \ge 1$, be independent, with $X_n$ and $Y_n$ independent
normal with mean $\mu$ and variance $v$: the null hypothesis that the two arms have the same mean
$\mu$ (`pairedGaussianNullLaw`). Let $H$ be a probability measure on $\mathbb{R}$, the mixing
distribution of the effect $\theta$, let
$\Lambda_n = \int \prod_{i=1}^{n} f_\theta(X_i, Y_i)/f_0(X_i, Y_i)\, dH(\theta)$ be the mixture
likelihood ratio of the first $n$ pairs (`pairedMixtureLR`), where $f_\theta(x, y)$ is the
density of $N(\theta, 2v)$ at $y - x$, and let $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ be
the running p-value (`runningPValue`). Then for every real $\alpha$,

$$P(\exists n \ge 0,\ p_n \le \alpha) \le \max\{\alpha, 0\}.$$

The likelihood ratio depends on the pairs only through the differences $Y_i - X_i$, and the bound
holds for every common mean $\mu$: the null hypothesis $\mu_0 = \mu_1$ is composite. The source
restricts $H$ to distributions with an everywhere continuous positive density, and defines always
validity through stopping times that may be infinite (its Definition 1); it is proved here for
every probability measure $H$, as a bound on the event that $p_n \le \alpha$ at some finite time
$n$. In Lean, `ω i` is the pair $(X_{i+1}, Y_{i+1})$ and the bound is `ENNReal.ofReal α`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 6.1 of the unpaginated
official arXiv HTML rendering <https://arxiv.org/html/1512.04922> (states that the p-value derived
from this mSPRT is always valid for the composite null hypothesis $\theta = 0$), with Section 4,
Definition 1 and Theorem 1, p. 13, and Section 5.2, equations (7)–(9), p. 18. -/
theorem measure_exists_runningPValue_pairedMixtureLR_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (H : Measure ℝ) [IsProbabilityMeasure H] (α : ℝ) :
    pairedGaussianNullLaw μ v {ω | ∃ n, runningPValue (pairedMixtureLR v H) n ω ≤ α} ≤
      ENNReal.ofReal α :=
  measure_exists_runningPValue_le (isTestSupermartingale_pairedMixtureLR μ hv H).isEProcess α

/-- **Type I error of the paired Gaussian mSPRT.** In the setting of
`measure_exists_runningPValue_pairedMixtureLR_le` (pairs with independent $N(\mu, v)$ entries,
$v > 0$, any probability measure $H$ mixing the effects, mixture likelihood ratio $\Lambda_n$ and
running p-value $p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$), for every $\alpha \ge 0$ the
probability that $p_n \le \alpha$ at some time $n \ge 0$, that is, that the mSPRT at level
$\alpha$ ever rejects, is at most $\alpha$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 6.1 of the unpaginated
official arXiv HTML rendering <https://arxiv.org/html/1512.04922>, with Section 5.2, equations
(8)–(9), p. 18. -/
theorem measureReal_exists_runningPValue_pairedMixtureLR_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (H : Measure ℝ) [IsProbabilityMeasure H] {α : ℝ} (hα : 0 ≤ α) :
    (pairedGaussianNullLaw μ v).real {ω | ∃ n, runningPValue (pairedMixtureLR v H) n ω ≤ α} ≤
      α :=
  ENNReal.toReal_le_of_le_ofReal hα (measure_exists_runningPValue_pairedMixtureLR_le μ hv H α)

open MathlibExt.Probability.Statistics.MultipleTesting in
/-- **The paired Gaussian mSPRT p-value at any random time.** In the setting of
`measure_exists_runningPValue_pairedMixtureLR_le` (pairs with independent $N(\mu, v)$ entries,
$v > 0$, any probability measure $H$ mixing the effects, running p-value
$p_n = 1/\max\{1, \Lambda_1, \dots, \Lambda_n\}$ of the mixture likelihood ratio), let $T$ be any
map from the sequences of pairs to $\mathbb{N}$, not necessarily a stopping time or measurable.
Then for every $\alpha \in [0, 1]$ the set of outcomes with $p_T \le \alpha$ has outer measure at
most $\alpha$ (`IsValidPValue`). No measurability of $p_T$ is claimed.

The source's Definition 1 also allows infinite stopping times, which are not covered here.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, *Operations Research* 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135.
The copy read, whose numbering and pages are used here, is the three-author preprint R. Johari,
L. Pekelis and D. Walsh, arXiv:1512.04922v3, 2019, DOI 10.48550/arXiv.1512.04922,
<http://arxiv.org/pdf/1512.04922v3.pdf> (pages of this v3 PDF): Section 4, Definition 1 and equation
(3), p. 13, and Section 6.1 of the unpaginated official arXiv HTML rendering
<https://arxiv.org/html/1512.04922>. -/
theorem isValidPValue_runningPValue_pairedMixtureLR_at (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (H : Measure ℝ) [IsProbabilityMeasure H] (T : (ℕ → ℝ × ℝ) → ℕ) :
    IsValidPValue (pairedGaussianNullLaw μ v)
      fun ω ↦ runningPValue (pairedMixtureLR v H) (T ω) ω :=
  isValidPValue_runningPValue_at (isTestSupermartingale_pairedMixtureLR μ hv H).isEProcess T

end ProbabilityTheory
