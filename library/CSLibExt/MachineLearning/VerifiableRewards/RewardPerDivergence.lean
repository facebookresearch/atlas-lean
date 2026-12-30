/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.InformationTheory.ParametricFisherDivergences

/-!
# What a small change of the logits buys, and what it costs

One update of a softmax policy changes its logits a little. How much expected reward does it bring
for its divergence from the old policy, and is the policy gradient a good use of a small divergence
budget? Here $\pi = \mathrm{softmax}(z)$ is a policy on a nonempty finite set of answers (every law
with positive masses is one), $r$ a reward, $d$ a direction of the logits,
$\pi_s = \mathrm{softmax}(z + s d)$, and means, variances and covariances are taken under $\pi$.

* `first_order`: the expected reward of $\pi_s$ has derivative $\mathrm{Cov}_\pi(d, r)$ at $0$, and
  $\mathrm{KL}(\pi_s \Vert \pi)/s^2 \to \mathrm{Var}_\pi(d)/2$ as $s \to 0$, $s \ne 0$.
* `reward_per_divergence`: when $\mathrm{Var}_\pi(d) > 0$, the change of the expected reward per
  root of twice the divergence, for positive steps in the direction $d$ tending to $0$, tends to
  $\mathrm{Cov}_\pi(d, r)/\sqrt{\mathrm{Var}_\pi(d)}$; this signed rate is at most
  $\sqrt{\mathrm{Var}_\pi(r)}$, with equality, when $\mathrm{Var}_\pi(r) > 0$, exactly for
  $d = a r + b$ with $a > 0$.
* `logit_gradient`: the gradient of the expected reward in the logits is $\pi(r - \sum \pi r)$; for
  one right answer and at least one wrong answer it is a best direction exactly when all wrong
  answers have the same probability.
* `one_right_answer`: for one right answer of probability $p$, the covariances of the policy
  gradient, the identity $g(w) - g(w') = -p(q_w - q_{w'})$ for wrong answers (the logit of the more
  likely one decreases by more), and its share $\rho \le 1$ of the best rate in closed form.
* `rare_right_answer`: for two wrong answers with fixed shares $c$ and $1 - c$ of the wrong mass,
  $0 < c < 1$, $\rho \to 0$ as $p \to 0$ when $c \ne 1/2$, and $\rho = 1$ for every $0 < p < 1$ when
  $c = 1/2$.

**Reading.** The first two results consider an arbitrary direction of the logits; then the exact
policy gradient is compared with the best such direction. The rate is the signed change of the
expected reward per square root of twice the divergence, in the limit of positive step sizes tending
to $0$. The natural policy gradient, which moves every logit by its reward, has the largest rate,
$\sqrt{\mathrm{Var}_\pi(r)}$; when $\mathrm{Var}_\pi(r) > 0$, a small gain $\gamma > 0$ costs with
it a divergence of about $\gamma^2/(2\mathrm{Var}_\pi(r))$ (not formalized). The policy gradient
reaches the share $\rho$ of this rate. Reading $\rho$ as a share requires a positive variance of the
reward and a direction of positive variance; for one right answer this holds when there is at least
one wrong answer. With a single answer the best rate is $0$ and the displayed share is $0$ by
convention, and a constant direction changes neither the policy nor the reward and has divergence
$0$. With one right answer of probability $0 < p < 1$, the centred policy gradient is its projection
onto the centred reward plus a remainder orthogonal to the reward under $\pi$. When the wrong
answers have unequal probabilities, the remainder changes their relative probabilities; with equal
probabilities of the wrong answers it is zero. It contributes no reward to first order and accounts
for the fraction $1 - \rho^2$ of the quadratic coefficient of the divergence. For two wrong answers
with fixed unequal shares of the wrong mass this fraction tends to $1$ as $p \to 0$ (not
formalized); here the limit of small steps is taken first, at each fixed policy. For shares $3/4$
and $1/4$, $\rho \approx 0.92$, $0.60$ and $0.23$ for $p = 1/10$, $1/100$ and $1/1000$ (computed,
not formalized), and $\rho^2 = 169/469$ exactly for $p = 1/100$. Not claimed: large steps, sampled
gradients, shared parameters, or which method learns faster in the end.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §7.11, Theorem 7.22, (7.68)–(7.69), p. 141, for the local coefficients,
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> (not read; unverified).
* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*,
  preprint, 2025 (not read; unverified), for a softmax policy updated by one small policy-gradient
  step, to first order in the step; the gradient for every real reward is derived in the library.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma
  C.1; JMLR 22(98) (2021), equation (10) and Lemma 40; A. Agarwal, N. Jiang, S. M. Kakade and W.
  Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified).
* Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42, concluding
  discussion before Definition 8.3.10 (not read; unverified).
* T. A. B. Snijders, *Markov chain Monte Carlo estimation of exponential random graph models*,
  Journal of Social Structure 3 (2002), Section 6, equation (26) (not read; unverified).
* S. Kakade, *A Natural Policy Gradient*, NIPS 2001 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.RewardPerDivergence

open Finset Real Filter Topology MathlibExt.Probability.FiniteProbability

variable {Y : Type*} [Fintype Y]

-- The covariance under weights of total one, as the mean of the product minus the product of
-- the means, written with sums.
private theorem covariance_eq_sums {q : Y → ℝ} (hq : ∑ y, q y = 1) (f g : Y → ℝ) :
    covariance q f g = ∑ y, q y * f y * g y - (∑ y, q y * f y) * (∑ y, q y * g y) := by
  rw [covariance_eq_sub hq]
  simp only [expectation]
  congr 1
  exact sum_congr rfl fun y _ => by ring

-- The covariance as a sum of centred products.
private theorem covariance_eq_sum (q f g : Y → ℝ) :
    covariance q f g = ∑ y, q y * (f y - ∑ x, q x * f x) * (g y - ∑ x, q x * g x) := by
  simp only [covariance, expectation]
  exact sum_congr rfl fun y _ => by ring

-- With weights of total one, the covariance is the mean of `f` times the centred `g`.
private theorem covariance_eq_sum_mul {q : Y → ℝ} (hq : ∑ y, q y = 1) (f g : Y → ℝ) :
    covariance q f g = ∑ y, q y * f y * (g y - ∑ x, q x * g x) := by
  rw [covariance_eq_sums hq]
  generalize hmg : ∑ x, q x * g x = mg
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]

-- With weights of total one, the covariance is the mean of the centred `f` times `g`.
private theorem covariance_eq_sum_mul' {q : Y → ℝ} (hq : ∑ y, q y = 1) (f g : Y → ℝ) :
    covariance q f g = ∑ y, q y * (f y - ∑ x, q x * f x) * g y := by
  rw [covariance_comm, covariance_eq_sum_mul hq]
  exact sum_congr rfl fun y _ => by ring

-- The variance of `f - a g`, expanded.
private theorem variance_sub_mul (q f g : Y → ℝ) (a : ℝ) :
    variance q (fun y => f y - a * g y) =
      variance q f - 2 * a * covariance q f g + a ^ 2 * variance q g := by
  have e : (fun y => f y - a * g y) = fun y => 1 * f y + (-a) * g y := funext fun y => by ring
  rw [← covariance_self, e, covariance_linear_left, covariance_linear_right,
    covariance_linear_right, covariance_self, covariance_self, covariance_comm q g f]
  ring

-- A function of variance zero under positive weights is constant, equal to its mean.
private theorem eq_mean_of_variance_eq_zero {q : Y → ℝ} (hq : ∀ y, 0 < q y) {f : Y → ℝ}
    (h : variance q f = 0) (y : Y) : f y = ∑ x, q x * f x := by
  rw [← covariance_self, covariance_eq_sum] at h
  have hnn : ∀ y ∈ (univ : Finset Y),
      0 ≤ q y * (f y - ∑ x, q x * f x) * (f y - ∑ x, q x * f x) := fun y _ => by
    rw [mul_assoc]
    exact mul_nonneg (hq y).le (mul_self_nonneg _)
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 h y (mem_univ y)
  rw [mul_assoc] at h0
  have := (mul_eq_zero.1 h0).resolve_left (hq y).ne'
  have := mul_self_eq_zero.1 this
  linarith

-- The covariance of an affine function of `g` with `h`, for weights of total one.
private theorem covariance_affine {q : Y → ℝ} (hq : ∑ y, q y = 1) (g h : Y → ℝ) (a b : ℝ) :
    covariance q (fun y => a * g y + b) h = a * covariance q g h := by
  have hl := covariance_linear_left q g (fun _ => (1 : ℝ)) h a b
  simp only [mul_one] at hl
  have h0 : covariance q (fun _ => (1 : ℝ)) h = 0 := by
    simp only [covariance, expectation_const hq, sub_self, zero_mul]
  rw [hl, h0, mul_zero, add_zero]

-- Cauchy–Schwarz for covariances under positive weights, with its equality case.
private theorem covariance_bound {q : Y → ℝ} (hq0 : ∀ y, 0 < q y) (hq : ∑ y, q y = 1)
    (f g : Y → ℝ) :
    covariance q f g / √(variance q f) ≤ √(variance q g) ∧
    (0 < variance q g → (covariance q f g / √(variance q f) = √(variance q g) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ y, f y = a * g y + b)) := by
  set C := covariance q f g with hC
  set Vf := variance q f with hVf
  set Vg := variance q g with hVg
  have hVf0 : 0 ≤ Vf := variance_nonneg (fun y => (hq0 y).le) f
  have hVg0 : 0 ≤ Vg := variance_nonneg (fun y => (hq0 y).le) g
  have hCS : C ^ 2 ≤ Vf * Vg := covariance_sq_le_variance_mul_variance fun y => (hq0 y).le
  have hle : C / √Vf ≤ √Vg := by
    rcases hVf0.lt_or_eq with hpos | hzero
    · rw [div_le_iff₀ (Real.sqrt_pos.2 hpos), ← Real.sqrt_mul hVg0]
      calc C ≤ |C| := le_abs_self C
        _ = √(C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
        _ ≤ √(Vg * Vf) := Real.sqrt_le_sqrt (by linarith)
    · rw [← hzero, Real.sqrt_zero, div_zero]
      exact Real.sqrt_nonneg _
  refine ⟨hle, fun hg => ⟨fun heq => ?_, ?_⟩⟩
  · have hsg : 0 < √Vg := Real.sqrt_pos.2 hg
    have hVfpos : 0 < Vf := by
      rcases hVf0.lt_or_eq with h | h
      · exact h
      · rw [← h, Real.sqrt_zero, div_zero] at heq
        linarith
    have hsf : 0 < √Vf := Real.sqrt_pos.2 hVfpos
    have hCeq : C = √Vf * √Vg := by
      field_simp at heq
      linarith
    have hC2 : C ^ 2 = Vf * Vg := by
      rw [hCeq, mul_pow, Real.sq_sqrt hVf0, Real.sq_sqrt hVg0]
    refine ⟨C / Vg, ∑ x, q x * (f x - C / Vg * g x), div_pos (by rw [hCeq]; positivity) hg,
      fun y => ?_⟩
    have hzero : variance q (fun y => f y - C / Vg * g y) = 0 := by
      rw [variance_sub_mul]
      field_simp
      nlinarith
    have := eq_mean_of_variance_eq_zero hq0 hzero y
    linarith
  · rintro ⟨a, b, ha, hf⟩
    have hfun : f = fun y => a * g y + b := funext hf
    have h1 : C = a * Vg := by rw [hC, hfun, covariance_affine hq, covariance_self]
    have h2 : Vf = a ^ 2 * Vg := by rw [hVf, hfun, variance_affine hq]
    rw [h1, h2, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    have hsg : 0 < √Vg := Real.sqrt_pos.2 hg
    field_simp
    rw [Real.sq_sqrt hVg0]

/-- **For a softmax policy $\pi$ on a nonempty finite set of answers, a reward $r$ and a direction
$d$ of the logits, the expected reward of $\pi_s = \mathrm{softmax}(z + s d)$ has derivative
$\mathrm{Cov}_\pi(d, r)$ at $s = 0$, and $\mathrm{KL}(\pi_s \Vert \pi)/s^2$ tends to
$\mathrm{Var}_\pi(d)/2$ as $s \to 0$, $s \ne 0$.** Let $Y$ be a nonempty finite set of answers,
$z \in \mathbb{R}^Y$ logits and $\pi = \mathrm{softmax}(z)$,
$\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$; every law with positive masses is of this form, with
$z = \log \pi$. Let $r, d \in \mathbb{R}^Y$, $\pi_s = \mathrm{softmax}(z + s d)$ and
$J(s) = \sum_y \pi_s(y) r(y)$.

1. $J$ has derivative $\mathrm{Cov}_\pi(d, r)$ at $s = 0$.
2. $\mathrm{KL}(\pi_s \Vert \pi) / s^2 = \sum_y \pi_s(y) \log(\pi_s(y)/\pi(y)) / s^2$ tends to
   $\mathrm{Var}_\pi(d)/2$ as $s \to 0$ with $s \ne 0$.

Source: derived here, except that item 1 is obtained by applying the gradient of the expected reward
of a softmax policy to the direction $d$: G. Cui et al., *The Entropy Mechanism of Reinforcement
Learning for Reasoning Language Models*, preprint, 2025 (not read; unverified), for a softmax policy
updated by one small policy-gradient step, to first order in the step; the gradient for every real
reward is derived in the library; and item 2 is the case of the family $\pi_s$, whose derivative at
$0$ is $\pi(d - \sum \pi d)$, of: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §7.11, Theorem 7.22, (7.68)–(7.69), p. 141, for the
local coefficients, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> (not read;
unverified). When the answer set is in bijection with the simple graphs on a fixed finite vertex
set, item 1 is also a case of the derivative of a mean in: T. A. B. Snijders, *Markov chain Monte
Carlo estimation of exponential random graph models*, Journal of Social Structure 3 (2002), Section
6, equation (26) (not read; unverified). -/
theorem first_order [Nonempty Y] (z r d : Y → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ y, softmax (z + s • d) y * r y) (covariance (softmax z) d r) 0 ∧
    Tendsto (fun s : ℝ =>
        (∑ y, softmax (z + s • d) y * log (softmax (z + s • d) y / softmax z y)) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (variance (softmax z) d / 2)) := by
  have hq1 : ∑ y, softmax z y = 1 := sum_softmax z
  refine ⟨?_, ?_⟩
  · have h := HasDerivAt.fun_sum (u := (univ : Finset Y))
      (A := fun y s => softmax (z + s • d) y * r y)
      (fun y _ => (hasDerivAt_softmax_line z d y).mul_const (r y))
    refine h.congr_deriv ?_
    rw [covariance_eq_sum_mul' hq1]
    refine sum_congr rfl fun y _ => ?_
    simp only [dotProduct, mul_comm (d _) (softmax z _)]
  · have h := InformationTheory.parametric_fisher_divergences
      (fun t x => softmax (z + t • d) x) (fun x => softmax z x * (d x - d ⬝ᵥ softmax z))
      (fun t x => (softmax_pos _ x).le) (fun t => sum_softmax _)
      (fun x => by simpa using softmax_pos z x) (fun x => hasDerivAt_softmax_line z d x)
    obtain ⟨-, -, -, hD⟩ := h
    simp only [zero_smul, add_zero] at hD
    convert hD using 2
    congr 1
    have hdot : d ⬝ᵥ softmax z = ∑ x, softmax z x * d x := by
      simp only [dotProduct, mul_comm]
    rw [hdot]
    rw [← covariance_self, covariance_eq_sum]
    refine sum_congr rfl fun y _ => ?_
    have := (softmax_pos z y).ne'
    field_simp

/-- **For a softmax policy $\pi$ on a nonempty finite set of answers, a reward $r$ and a direction
$d$ of the logits, the change of the expected reward per root of twice the divergence, for positive
steps in the direction $d$ tending to $0$, tends to
$\mathrm{Cov}_\pi(d, r)/\sqrt{\mathrm{Var}_\pi(d)}$ when $\mathrm{Var}_\pi(d) > 0$; this signed rate
is at most $\sqrt{\mathrm{Var}_\pi(r)}$, and for $\mathrm{Var}_\pi(r) > 0$ it equals
$\sqrt{\mathrm{Var}_\pi(r)}$ exactly when $d = a r + b$ with $a > 0$.** Let $Y$ be a nonempty finite
set of answers, $z \in \mathbb{R}^Y$ logits and $\pi = \mathrm{softmax}(z)$,
$\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$; every law with positive masses is of this form, with
$z = \log \pi$. Let $r, d \in \mathbb{R}^Y$, $\pi_s = \mathrm{softmax}(z + s d)$ and
$J(s) = \sum_y \pi_s(y) r(y)$.

1. If $\mathrm{Var}_\pi(d) > 0$, then $(J(s) - J(0))/\sqrt{2\,\mathrm{KL}(\pi_s \Vert \pi)}$ tends
   to $\mathrm{Cov}_\pi(d, r)/\sqrt{\mathrm{Var}_\pi(d)}$ as $s \to 0$ with $s > 0$.
2. $\mathrm{Cov}_\pi(d, r)/\sqrt{\mathrm{Var}_\pi(d)} \le \sqrt{\mathrm{Var}_\pi(r)}$.
3. If $\mathrm{Var}_\pi(r) > 0$, equality holds in item 2 if and only if there are $a > 0$ and $b$
   with $d(y) = a r(y) + b$ for every $y$.

For $\mathrm{Var}_\pi(d) = 0$ the quotient in items 2 and 3 is $0/0$, read as $0$ (then
$\mathrm{Cov}_\pi(d, r) = 0$ as well). The directions $a r + b$ with $a > 0$ are those of the
natural policy gradient, which moves every logit by the reward, up to a constant.

Source: derived here, except that for $\mathrm{Var}_\pi(d) > 0$ and $\mathrm{Var}_\pi(r) > 0$ items
2 and 3 are the largest directional derivative and its attaining direction for the linear function
$u \mapsto \sum_y \sqrt{\pi(y)}(r(y) - \sum \pi r) u_y$ on Euclidean space $\mathbb{R}^Y$ and the
unit vector $u = \sqrt{\pi}(d - \sum \pi d)/\sqrt{\mathrm{Var}_\pi(d)}$: Jiří Lebl, [*Basic Analysis
II*, v6.3](https://www.jirka.org/ra/), §8.3.3, p. 42, concluding discussion before Definition 8.3.10
(not read; unverified). The cases of variance $0$ are derived here from the identities for the
covariance and the convention for the quotient. Background: S. Kakade, *A Natural Policy Gradient*,
NIPS 2001 (not read; unverified). -/
theorem reward_per_divergence [Nonempty Y] (z r d : Y → ℝ) :
    (0 < variance (softmax z) d →
      Tendsto (fun s : ℝ => (∑ y, softmax (z + s • d) y * r y - ∑ y, softmax z y * r y) /
          √(2 * ∑ y, softmax (z + s • d) y * log (softmax (z + s • d) y / softmax z y)))
        (𝓝[>] 0) (𝓝 (covariance (softmax z) d r / √(variance (softmax z) d)))) ∧
    covariance (softmax z) d r / √(variance (softmax z) d) ≤ √(variance (softmax z) r) ∧
    (0 < variance (softmax z) r →
      (covariance (softmax z) d r / √(variance (softmax z) d) = √(variance (softmax z) r) ↔
        ∃ a b : ℝ, 0 < a ∧ ∀ y, d y = a * r y + b)) := by
  obtain ⟨hb, he⟩ := covariance_bound (softmax_pos z) (sum_softmax z) d r
  refine ⟨fun hVd => ?_, hb, he⟩
  obtain ⟨hJ, hK⟩ := first_order z r d
  have hJ' := hJ.tendsto_slope_zero
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hJ'
  have hpos : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_gt hs
  have hsq : Tendsto (fun s : ℝ => √(2 * ∑ y, softmax (z + s • d) y *
      log (softmax (z + s • d) y / softmax z y)) / s) (𝓝[>] 0) (𝓝 √(variance (softmax z) d)) := by
    have h2 := ((hK.const_mul 2).sqrt).mono_left hpos
    rw [show 2 * (variance (softmax z) d / 2) = variance (softmax z) d by ring] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mul_div_assoc', Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq (le_of_lt hs)]
  have hfin := (hJ'.mono_left hpos).div hsq (Real.sqrt_pos.2 hVd).ne'
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (s : ℝ) ≠ 0 := ne_of_gt hs
  simp only [Pi.div_apply]
  rw [inv_mul_eq_div, div_div_div_cancel_right₀ hs']

/-- **For a softmax policy $\pi$ with logits $z$ on a nonempty finite set of answers and a reward
$r$, the derivative of the expected reward in the logit of $y$ is $\pi(y)(r(y) - \sum \pi r)$; for a
reward that is $1$ on one right answer and $0$ elsewhere, this vector has the form $a r + b$ with
$a > 0$ exactly when all wrong answers have the same probability.** Let $Y$ be a nonempty finite set
of answers, $z \in \mathbb{R}^Y$ logits and $\pi = \mathrm{softmax}(z)$,
$\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$; every law with positive masses is of this form, with
$z = \log \pi$. Let $r \in \mathbb{R}^Y$ and $\bar r = \sum_y \pi(y) r(y)$.

1. For every $y_0$, $s \mapsto \sum_y \mathrm{softmax}(z + s e_{y_0})(y) r(y)$ has derivative
   $\pi(y_0)(r(y_0) - \bar r)$ at $s = 0$, where $e_{y_0}$ is $1$ at $y_0$ and $0$ elsewhere.
2. If $r = 1$ at $y_1$ and $r = 0$ elsewhere, there are $a > 0$ and $b$ with
   $\pi(y)(r(y) - \bar r) = a r(y) + b$ for every $y$ if and only if $\pi(w) = \pi(w')$ for all
   $w, w' \ne y_1$.

Source: derived here, except that item 1 is a coordinate of the gradient in: G. Cui et al., *The
Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*, preprint, 2025 (not
read; unverified), for a softmax policy updated by one small policy-gradient step, to first order in
the step; the gradient for every real reward is derived in the library; and, for one state and
discount $0$, a case of the policy gradient theorem for softmax policies in: A. Agarwal, S. M.
Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods: Optimality,
Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma C.1; JMLR 22(98)
(2021), equation (10) and Lemma 40; A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement
Learning: Theory and Algorithms*, https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma
12.2 (not read; unverified). -/
theorem logit_gradient [Nonempty Y] [DecidableEq Y] (z r : Y → ℝ) :
    (∀ y₀, HasDerivAt (fun s : ℝ => ∑ y, softmax (z + s • Pi.single y₀ 1) y * r y)
      (softmax z y₀ * (r y₀ - ∑ y, softmax z y * r y)) 0) ∧
    ∀ y₁, (∀ y, r y = if y = y₁ then 1 else 0) →
      ((∃ a b : ℝ, 0 < a ∧
          ∀ y, softmax z y * (r y - ∑ x, softmax z x * r x) = a * r y + b) ↔
        ∀ w w', w ≠ y₁ → w' ≠ y₁ → softmax z w = softmax z w') := by
  have hq1 : ∑ y, softmax z y = 1 := sum_softmax z
  refine ⟨fun y₀ => ?_, fun y₁ hr => ?_⟩
  · refine (first_order z r (Pi.single y₀ 1)).1.congr_deriv ?_
    rw [covariance_eq_sum_mul hq1]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  · have hmean : ∑ x, softmax z x * r x = softmax z y₁ := by
      simp only [hr, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hp := softmax_pos z y₁
    rw [hmean]
    constructor
    · rintro ⟨a, b, -, h⟩ w w' hw hw'
      have h1 := h w
      have h2 := h w'
      simp only [hr, hw, hw', ite_false, mul_zero, zero_add, zero_sub] at h1 h2
      have : softmax z y₁ * softmax z w = softmax z y₁ * softmax z w' := by linarith
      exact mul_left_cancel₀ hp.ne' this
    · intro hall
      by_cases hex : ∃ w₀, w₀ ≠ y₁
      · obtain ⟨w₀, hw₀⟩ := hex
        refine ⟨softmax z y₁ * (1 - softmax z y₁) + softmax z y₁ * softmax z w₀,
          -(softmax z y₁ * softmax z w₀), ?_, fun y => ?_⟩
        · have h1 : softmax z y₁ ≤ 1 := by
            rw [← hq1]
            exact single_le_sum (fun y _ => (softmax_pos z y).le) (mem_univ _)
          have := softmax_pos z w₀
          nlinarith
        · by_cases hy : y = y₁
          · subst hy
            simp only [hr, ite_true]
            ring
          · simp only [hr, hy, ite_false, hall y w₀ hy hw₀]
            ring
      · simp only [not_exists, not_not] at hex
        have hall1 : ∀ y, y = y₁ := hex
        have hp1 : softmax z y₁ = 1 := by
          rw [← hq1, Fintype.sum_eq_single y₁ fun y hy => absurd (hall1 y) hy]
        refine ⟨1, -1, one_pos, fun y => ?_⟩
        rw [hall1 y, hp1]
        simp [hr]

-- The three covariances for one right answer, for weights of total one.
private theorem right_answer_covs [DecidableEq Y] {q r : Y → ℝ} {y₁ : Y} (hq : ∑ y, q y = 1)
    (hr : ∀ y, r y = if y = y₁ then 1 else 0) :
    covariance q (fun y => q y * (r y - q y₁)) r =
      q y₁ ^ 2 * ((1 - q y₁) ^ 2 + ∑ w ∈ univ.erase y₁, q w ^ 2) ∧
    variance q (fun y => q y * (r y - q y₁)) =
      q y₁ ^ 2 * (q y₁ * (1 - q y₁) ^ 2 + ∑ w ∈ univ.erase y₁, q w ^ 3 -
        (q y₁ * (1 - q y₁) - ∑ w ∈ univ.erase y₁, q w ^ 2) ^ 2) ∧
    variance q r = q y₁ * (1 - q y₁) := by
  have split : ∀ F : Y → ℝ, ∑ y, F y = F y₁ + ∑ w ∈ univ.erase y₁, F w := fun F =>
    (add_sum_erase _ _ (mem_univ _)).symm
  have hr1 : r y₁ = 1 := by simp [hr]
  have hr0 : ∀ w ∈ univ.erase y₁, r w = 0 := fun w hw => by simp [hr, ne_of_mem_erase hw]
  have e1 : ∑ y, q y * (q y * (r y - q y₁)) * r y = q y₁ * (q y₁ * (1 - q y₁)) := by
    rw [split, sum_eq_zero fun w hw => by rw [hr0 w hw]; ring, hr1]
    ring
  have e2 : ∑ y, q y * (q y * (r y - q y₁)) =
      q y₁ * (q y₁ * (1 - q y₁)) - q y₁ * ∑ w ∈ univ.erase y₁, q w ^ 2 := by
    have : ∑ w ∈ univ.erase y₁, q w * (q w * (r w - q y₁)) =
        ∑ w ∈ univ.erase y₁, (-q y₁) * q w ^ 2 :=
      sum_congr rfl fun w hw => by rw [hr0 w hw]; ring
    rw [split, hr1, this, ← mul_sum]
    ring
  have e3 : ∑ y, q y * r y = q y₁ := by
    rw [split, sum_eq_zero fun w hw => by rw [hr0 w hw]; ring, hr1]
    ring
  have e4 : ∑ y, q y * (q y * (r y - q y₁)) * (q y * (r y - q y₁)) =
      q y₁ * (q y₁ * (1 - q y₁)) ^ 2 + q y₁ ^ 2 * ∑ w ∈ univ.erase y₁, q w ^ 3 := by
    have : ∑ w ∈ univ.erase y₁, q w * (q w * (r w - q y₁)) * (q w * (r w - q y₁)) =
        ∑ w ∈ univ.erase y₁, q y₁ ^ 2 * q w ^ 3 :=
      sum_congr rfl fun w hw => by rw [hr0 w hw]; ring
    rw [split, hr1, this, ← mul_sum]
    ring
  have e5 : ∑ y, q y * r y * r y = q y₁ := by
    rw [split, sum_eq_zero fun w hw => by rw [hr0 w hw]; ring, hr1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [covariance_eq_sums hq, e1, e2, e3]
    ring
  · rw [← covariance_self, covariance_eq_sums hq, e4, e2]
    ring
  · rw [← covariance_self, covariance_eq_sums hq, e5, e3]
    ring

-- The share of the best rate in closed form.
private theorem share_eq {p X V : ℝ} (hp : 0 < p) :
    p ^ 2 * X / √(p ^ 2 * V) / √(p * (1 - p)) = √p * X / (√(1 - p) * √V) := by
  have hs : 0 < √p := Real.sqrt_pos.2 hp
  have hss : √p * √p = p := Real.mul_self_sqrt hp.le
  rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le, Real.sqrt_mul hp.le, div_div]
  have e : p ^ 2 * X = (p * √p) * (√p * X) := by
    calc p ^ 2 * X = p * (√p * √p) * X := by rw [hss]; ring
      _ = (p * √p) * (√p * X) := by ring
  rw [e, show p * √V * (√p * √(1 - p)) = (p * √p) * (√(1 - p) * √V) by ring]
  exact mul_div_mul_left _ _ (mul_pos hp hs).ne'

/-- **For a softmax policy on a nonempty finite set of answers with one right answer $y_1$ of
probability $p$, a reward $1$ on it and $0$ elsewhere, and $S$ and $T$ the sums of the squares and
of the cubes of the probabilities $q_w$ of the wrong answers, the policy gradient $g = \pi(r - p)$
has $\mathrm{Cov}(g, r) = p^2((1 - p)^2 + S)$,
$\mathrm{Var}(g) = p^2(p(1 - p)^2 + T - (p(1 - p) - S)^2)$ and $\mathrm{Var}(r) = p(1 - p)$, it
decreases the logit of the more likely of two wrong answers by more, with
$g(w) - g(w') = -p(q_w - q_{w'})$, and its share of the best rate is
$\rho = \sqrt p\,((1 - p)^2 + S)/(\sqrt{1 - p}\,\sqrt{p(1 - p)^2 + T - (p(1 - p) - S)^2}) \le 1$.**
Let $Y$ be a nonempty finite set of answers, $z \in \mathbb{R}^Y$ logits and
$\pi = \mathrm{softmax}(z)$, $\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$; every law with positive masses
is of this form, with $z = \log \pi$. Covariances are taken under $\pi$, $p = \pi(y_1)$,
$q_w = \pi(w)$, $S = \sum_{w \ne y_1} q_w^2$ and $T = \sum_{w \ne y_1} q_w^3$.

1. $\mathrm{Cov}(g, r) = p^2((1 - p)^2 + S)$.
2. $\mathrm{Var}(g) = p^2(p(1 - p)^2 + T - (p(1 - p) - S)^2)$.
3. $\mathrm{Var}(r) = p(1 - p)$.
4. $g(w) - g(w') = -p(q_w - q_{w'})$ for all wrong answers $w, w'$.
5. The share of the best rate
   $\rho = \mathrm{Cov}(g, r)/(\sqrt{\mathrm{Var}(g)}\sqrt{\mathrm{Var}(r)})$, with $x/0 = 0$,
   equals the closed form above.
6. $\rho \le 1$.

Item 4 is the change, per unit step, of the difference of the logits of two wrong answers: the logit
of the more likely one decreases by more. The share in item 5 is a fraction of a positive best rate
when there is at least one wrong answer; with a single answer it is $0$ by convention.

Source: derived here. -/
theorem one_right_answer [Nonempty Y] [DecidableEq Y] (z r : Y → ℝ) (y₁ : Y)
    (hr : ∀ y, r y = if y = y₁ then 1 else 0) :
    let q := softmax z
    let p := q y₁
    let S := ∑ w ∈ univ.erase y₁, q w ^ 2
    let T := ∑ w ∈ univ.erase y₁, q w ^ 3
    let g := fun y => q y * (r y - p)
    covariance q g r = p ^ 2 * ((1 - p) ^ 2 + S) ∧
    variance q g = p ^ 2 * (p * (1 - p) ^ 2 + T - (p * (1 - p) - S) ^ 2) ∧
    variance q r = p * (1 - p) ∧
    (∀ w w', w ≠ y₁ → w' ≠ y₁ → g w - g w' = -p * (q w - q w')) ∧
    covariance q g r / √(variance q g) / √(variance q r) =
      √p * ((1 - p) ^ 2 + S) / (√(1 - p) * √(p * (1 - p) ^ 2 + T - (p * (1 - p) - S) ^ 2)) ∧
    covariance q g r / √(variance q g) / √(variance q r) ≤ 1 := by
  intro q p S T g
  obtain ⟨h1, h2, h3⟩ := right_answer_covs (q := softmax z) (sum_softmax z) hr
  have hp : 0 < p := softmax_pos z y₁
  refine ⟨h1, h2, h3, fun w w' hw hw' => ?_, ?_, ?_⟩
  · simp only [g, hr, hw, hw', ite_false]
    ring
  · simp only [g] at h1 h2 ⊢
    rw [h1, h2, h3]
    exact share_eq hp
  · obtain ⟨hb, -⟩ := covariance_bound (softmax_pos z) (sum_softmax z) g r
    rcases (variance_nonneg (fun y => (softmax_pos z y).le) r).lt_or_eq with hpos | hzero
    · exact (div_le_one (Real.sqrt_pos.2 hpos)).2 hb
    · rw [← hzero, Real.sqrt_zero, div_zero]
      exact zero_le_one

/-- **For a right answer of probability $p$ and two wrong answers with fixed shares $c$ and $1 - c$
of the wrong mass, $0 < c < 1$, the share of the best rate reached by the policy gradient tends to
$0$ as $p \to 0$ when $c \ne 1/2$, and equals $1$ for every $0 < p < 1$ when $c = 1/2$.** Let
$q_p = (p, c(1 - p), (1 - c)(1 - p))$ on three answers, $r = (1, 0, 0)$, $g_p = q_p(r - p)$ and
$\rho(p) = \mathrm{Cov}(g_p, r)/(\sqrt{\mathrm{Var}(g_p)}\sqrt{\mathrm{Var}(r)})$, with covariances
under $q_p$ and $x/0 = 0$.

1. If $c \ne 1/2$, then $\rho(p) \to 0$ as $p \to 0$ with $p > 0$.
2. If $c = 1/2$, then $\rho(p) = 1$ for every $0 < p < 1$.

For $c \ne 1/2$, $\rho(p)$ is of the order of $\sqrt p$ (not formalized).

Source: derived here. -/
theorem rare_right_answer {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let q : ℝ → Fin 3 → ℝ := fun p => ![p, c * (1 - p), (1 - c) * (1 - p)]
    let r : Fin 3 → ℝ := ![1, 0, 0]
    let ρ : ℝ → ℝ := fun p =>
      covariance (q p) (fun y => q p y * (r y - p)) r /
        √(variance (q p) (fun y => q p y * (r y - p))) /
        √(variance (q p) r)
    (c ≠ 1 / 2 → Tendsto ρ (𝓝[>] 0) (𝓝 0)) ∧ (c = 1 / 2 → ∀ p, 0 < p → p < 1 → ρ p = 1) := by
  intro q r ρ
  have hq1 : ∀ p, ∑ y, q p y = 1 := fun p => by
    simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hr : ∀ y, r y = if y = 0 then 1 else 0 := fun y => by fin_cases y <;> simp [r]
  have hq0 : ∀ p, 0 < p → p < 1 → ∀ y, 0 < q p y := fun p hp hp1 y => by
    fin_cases y <;> simp [q] <;> nlinarith
  have herase : ∀ (F : Fin 3 → ℝ), ∑ w ∈ univ.erase (0 : Fin 3), F w = F 1 + F 2 := fun F => by
    rw [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_three]
    ring
  -- the closed form of the share for `0 < p`
  set A := c ^ 2 + (1 - c) ^ 2 with hA
  set B := c ^ 3 + (1 - c) ^ 3 with hB
  set F : ℝ → ℝ := fun p => √p * ((1 - p) ^ 2 + A * (1 - p) ^ 2) /
    (√(1 - p) * √(p * (1 - p) ^ 2 + B * (1 - p) ^ 3 - (p * (1 - p) - A * (1 - p) ^ 2) ^ 2))
    with hF
  have hρF : ∀ p, 0 < p → ρ p = F p := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := right_answer_covs (q := q p) (hq1 p) hr
    have e0 : q p 0 = p := by simp [q]
    simp only [herase] at h1 h2
    simp only [e0] at h1 h2 h3
    simp only [ρ, h1, h2, h3, share_eq hp, hF]
    congr 2
    · simp only [q, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, hA]
      ring_nf
    · simp only [q, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, hA, hB]
      ring_nf
  refine ⟨fun hc => ?_, fun hc p hp hp1 => ?_⟩
  · have hpos : 0 < B - A ^ 2 := by
      have e : B - A ^ 2 = c * (1 - c) * (2 * c - 1) ^ 2 := by rw [hA, hB]; ring
      rw [e]
      have : 2 * c - 1 ≠ 0 := fun h => hc (by linarith)
      have := sq_pos_of_ne_zero this
      have := mul_pos hc0 (sub_pos.2 hc1)
      positivity
    have hcont : Tendsto F (𝓝 0) (𝓝 (F 0)) := by
      refine ContinuousAt.tendsto ?_
      simp only [hF]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      norm_num
      exact (Real.sqrt_pos.2 hpos).ne'
    have hF0 : F 0 = 0 := by simp [hF]
    rw [hF0] at hcont
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hρF p hp).symm
  · obtain ⟨-, he⟩ := covariance_bound (hq0 p hp hp1) (hq1 p) (fun y => q p y * (r y - p)) r
    obtain ⟨-, -, h3⟩ := right_answer_covs (q := q p) (hq1 p) hr
    have e0 : q p 0 = p := by simp [q]
    rw [e0] at h3
    have hVr : 0 < variance (q p) r := by rw [h3]; nlinarith
    have heq := (he hVr).2 ⟨3 * p * (1 - p) / 2, -(p * (1 - p) / 2), by nlinarith, fun y => by
      fin_cases y <;> simp [q, r, hc] <;> ring⟩
    simp only [ρ, heq]
    exact div_self (Real.sqrt_pos.2 hVr).ne'

end Cslib.MachineLearning.VerifiableRewards.RewardPerDivergence
