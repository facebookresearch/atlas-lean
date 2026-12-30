/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.KLEstimate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.ControlVariate
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# How many samples measure a small KL divergence

During training one watches the KL divergence between the old and the new policy, estimated from
samples of the old one. Suppose in this overview that the old law $q$ and the new law $p$ charge
every answer in a finite set. With $r = p/q$, both $-\log r$ and $r - 1 - \log r$ have mean
$\mathrm{KL}(q \,\|\, p)$ under $q$. Which one should be averaged, and over how many samples?

The old law $q$ and the new law $p$ are probability mass functions on a finite set of answers, the
samples are drawn from $q$, and $\mathrm{KL} = \mathrm{KL}(q \,\|\, p)$ is the mean of $-\log r$
under $q$. The second estimate is the per-token estimate `klEstimate`.

* `ratio`: the ratio $r = p/q$.
* `same_mean`: when both laws charge every answer, $-\log r$ and $r - 1 - \log r$ both have the
  mean $\mathrm{KL}$, the second is nonnegative, and the first is negative at some answer when
  $p \ne q$.
* `variance_bounds`: when $|r - 1| \le c < 1$ at every answer, the variance of $-\log r$ is at least
  $(2(1 - c)/(1 + c)^2)\,\mathrm{KL} - \mathrm{KL}^2$, while the variance of $r - 1 - \log r$ is at
  most its mean square, which is at most $(c^2/(2(1 - c)))\,\mathrm{KL}$.
* `samples_needed`: for $p \ne q$ with $|r - 1| \le c < 1$ at every answer, $\tau > 0$ and the mean
  of $n \ge 1$ independent samples of $q$, a variance at most $(\tau\,\mathrm{KL})^2$ needs
  $n \ge (2(1 - c)/(1 + c)^2)/(\tau^2\,\mathrm{KL}) - 1/\tau^2$ samples with $-\log r$, while
  $n \ge c^2/(2(1 - c)\tau^2\,\mathrm{KL})$ samples are enough with $r - 1 - \log r$.
* `best_correction`: for $p \ne q$ with $|r - 1| \le c < 1$ at every answer, every estimate
  $-\log r + \beta(r - 1)$ has the mean $\mathrm{KL}$, its variance is least exactly at
  $\beta^* = E[(r - 1)\log r]/E[(r - 1)^2]$, and $1/(1 + c) \le \beta^* \le 1/(1 - c)$.
* `two_answers`: for $q = (1/2, 1/2)$ and $p = ((1 + x)/2, (1 - x)/2)$ with $|x| < 1$, the
  divergence is $-\log(1 - x^2)/2$, and the variances of the two estimates are $a^2$ and
  $(a - x)^2$ with $a = \log((1 + x)/(1 - x))/2$.

**Reading.** Take $p \ne q$ and $|r - 1| \le c < 1$ at every answer, with the answers drawn from
$q$. The estimate $r - 1 - \log r$ is nonnegative and its variance is at most $(c^2/(2(1 -
c)))\,\mathrm{KL}$. For $p \ne q$ and $|r - 1| \le c < 1$, the coefficient $1$ of the correction
$r - 1$ lies between $1 - c$ and $1 + c$ times the best one. Not claimed: samples from the new law,
answers that one law does not charge, tokens that depend on each other, gradients of the estimates.

## References

* J. Schulman, *Approximating KL Divergence*, blog note, 2020 (not read; unverified), for the ratio
  $r$, the mean of $-\log r$ and the estimate $r - 1 - \log r$, its unbiasedness and its
  nonnegativity.
* [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv
  preprint, 2024, arXiv:2402.03300v3, §4.1.1, equation (4) (not read;
  unverified)][shao2024deepseekmath], for the estimate $r - 1 - \log r$ as the per-token estimate of
  the KL penalty.
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, book draft, 2013, chapter 8, §8.9, p. 29
  (not read; unverified), for the preservation of the mean and the optimal coefficient with one
  control variate.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 2.3 (information inequality) (not read; unverified), for the positivity of
  the divergence of two different laws.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.KLEstimateVariance

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {Y : Type*}

/-- **Ratio of two laws.** For probability mass functions $q$ and $p$ on a set, the old and the new
law, and an answer $y$, the ratio $r(y) = p(y)/q(y)$ of the new to the old probability of $y$, with
$x/0 = 0$.

Source: the ratio $r = p/q$ at an answer drawn from the old law of J. Schulman, *Approximating KL
Divergence*, blog note, 2020 (not read; unverified). -/
noncomputable def ratio (q p : PMF Y) (y : Y) : ℝ :=
  (p y).toReal / (q y).toReal

/-! ### Three inequalities for the logarithm -/

-- For `|r - 1| ≤ c < 1`, `(r - 1) log r` lies between `(r - 1)² / (1 + c)` and
-- `(r - 1)² / (1 - c)`.
private theorem sq_div_le_mul_log {c r : ℝ} (hc : c < 1) (hr : |r - 1| ≤ c) :
    (r - 1) ^ 2 / (1 + c) ≤ (r - 1) * Real.log r ∧
      (r - 1) * Real.log r ≤ (r - 1) ^ 2 / (1 - c) := by
  have h0 : 0 ≤ c := (abs_nonneg _).trans hr
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hpos : 0 < r := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hlow' : (r - 1) / r ≤ Real.log r := by
    have : (r - 1) / r = 1 - r⁻¹ := by field_simp
    rw [this]; exact hlow
  rcases le_total 1 r with h1 | h1
  · constructor
    · calc (r - 1) ^ 2 / (1 + c) ≤ (r - 1) ^ 2 / r :=
            div_le_div_of_nonneg_left (sq_nonneg _) hpos (by linarith)
        _ = (r - 1) * ((r - 1) / r) := by ring
        _ ≤ (r - 1) * Real.log r := mul_le_mul_of_nonneg_left hlow' (by linarith)
    · calc (r - 1) * Real.log r ≤ (r - 1) * (r - 1) :=
            mul_le_mul_of_nonneg_left hup (by linarith)
        _ = (r - 1) ^ 2 / 1 := by ring
        _ ≤ (r - 1) ^ 2 / (1 - c) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · constructor
    · calc (r - 1) ^ 2 / (1 + c) ≤ (r - 1) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) one_pos (by linarith)
        _ = (r - 1) * (r - 1) := by ring
        _ ≤ (r - 1) * Real.log r := mul_le_mul_of_nonpos_left hup (by linarith)
    · calc (r - 1) * Real.log r ≤ (r - 1) * ((r - 1) / r) :=
            mul_le_mul_of_nonpos_left hlow' (by linarith)
        _ = (r - 1) ^ 2 / r := by ring
        _ ≤ (r - 1) ^ 2 / (1 - c) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

-- For `|r - 1| ≤ c < 1`, `(log r)² ≥ (r - 1)² / (1 + c)²`.
private theorem sq_div_le_sq_log {c r : ℝ} (hc : c < 1) (hr : |r - 1| ≤ c) :
    (r - 1) ^ 2 / (1 + c) ^ 2 ≤ Real.log r ^ 2 := by
  have h0 : 0 ≤ c := (abs_nonneg _).trans hr
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hpos : 0 < r := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 1 r with h1 | h1
  · have hlow' : (r - 1) / (1 + c) ≤ Real.log r := by
      have e : 1 - r⁻¹ = (r - 1) / r := by field_simp
      rw [e] at hlow
      exact (div_le_div_of_nonneg_left (by linarith) hpos (by linarith)).trans hlow
    have hl0 : 0 ≤ (r - 1) / (1 + c) := div_nonneg (by linarith) (by linarith)
    have := mul_le_mul hlow' hlow' hl0 (hl0.trans hlow')
    rw [div_mul_div_comm] at this
    rw [← sq, ← sq, div_le_iff₀ (by positivity)] at this
    linarith
  · have hc1 : 1 ≤ 1 + c := by linarith
    have h2 : (r - 1) ^ 2 ≤ Real.log r ^ 2 := by nlinarith
    have h3 : Real.log r ^ 2 ≤ Real.log r ^ 2 * (1 + c) ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hc1)
    linarith

-- For `|r - 1| ≤ c < 1`, `r - 1 - log r ≤ (r - 1)² / (2 (1 - c))`.
private theorem log_ge_sub_one_sub_sq {c r : ℝ} (hc : c < 1) (hr : |r - 1| ≤ c) :
    r - 1 - Real.log r ≤ (r - 1) ^ 2 / (2 * (1 - c)) := by
  have h0 : 0 ≤ c := (abs_nonneg _).trans hr
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hc' : 0 < 1 - c := by linarith
  set g : ℝ → ℝ := fun t => (t - 1) ^ 2 / (2 * (1 - c)) - (t - 1) + Real.log t with hg
  have hd : ∀ t, 0 < t → HasDerivAt g ((t - 1) / (1 - c) - 1 + t⁻¹) t := by
    intro t ht
    have h1 := (((hasDerivAt_id t).sub_const 1).pow 2).div_const (2 * (1 - c))
    have h2 := (hasDerivAt_id t).sub_const 1
    have h3 := Real.hasDerivAt_log ht.ne'
    have := (h1.sub h2).add h3
    convert this using 1
    · funext x
      simp only [hg, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
    · simp only [id]
      norm_num
      field_simp
  have hcont : ∀ s ⊆ Set.Ioi (0 : ℝ), ContinuousOn g s := fun s hs t ht =>
    (hd t (hs ht)).continuousAt.continuousWithinAt
  have hg1 : g 1 = 0 := by simp [hg]
  suffices 0 ≤ g r by simp only [hg] at this; linarith
  rcases le_total 1 r with h1 | h1
  · have hmono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hcont _ fun t ht => lt_of_lt_of_le one_pos ht)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (hd t (lt_trans one_pos ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : 1 < t := ht
        rw [(hd t (by linarith)).deriv]
        have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'.le
        have : 0 ≤ (t - 1) / (1 - c) := div_nonneg (by linarith) hc'.le
        have e : (t - 1) / (1 - c) - 1 + t⁻¹ = (t - 1) * ((1 - c)⁻¹ - t⁻¹) := by
          field_simp
          ring
        rw [e]
        refine mul_nonneg (by linarith) (sub_nonneg.2 ?_)
        exact inv_anti₀ hc' (by linarith)
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h1) h1
    linarith
  · have hanti : AntitoneOn g (Set.Icc (1 - c) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont _ fun t ht => lt_of_lt_of_le hc' ht.1) (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hd t (lt_trans hc' ht.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        obtain ⟨ht1, ht2⟩ := ht
        have htp : 0 < t := lt_trans hc' ht1
        rw [(hd t htp).deriv]
        have e : (t - 1) / (1 - c) - 1 + t⁻¹ = (t - 1) * ((1 - c)⁻¹ - t⁻¹) := by
          field_simp
          ring
        rw [e]
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 ?_)
        exact inv_anti₀ hc' ht1.le
    have := hanti ⟨by linarith, h1⟩ ⟨by linarith, le_rfl⟩ h1
    linarith

/-! ### Means and variances under the old law -/

-- If both laws charge an answer, `r = 1` there exactly when the two masses agree.
private theorem ratio_eq_one_iff {q p : PMF Y} {y : Y} (hq : q y ≠ 0) :
    ratio q p y = 1 ↔ q y = p y := by
  have := ENNReal.toReal_pos hq (q.apply_ne_top y)
  rw [ratio, div_eq_one_iff_eq this.ne', eq_comm]
  exact ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y) (p.apply_ne_top y)

-- The ratio is positive where both laws charge the answer.
private theorem ratio_pos {q p : PMF Y} {y : Y} (hq : q y ≠ 0) (hp : p y ≠ 0) :
    0 < ratio q p y :=
  div_pos (ENNReal.toReal_pos hp (p.apply_ne_top y)) (ENNReal.toReal_pos hq (q.apply_ne_top y))

-- If `|r - 1| ≤ c < 1` at every answer, both laws charge every answer.
private theorem ne_zero_of_ratio {q p : PMF Y} {c : ℝ} (hc : c < 1)
    (hr : ∀ y, |ratio q p y - 1| ≤ c) (y : Y) : q y ≠ 0 ∧ p y ≠ 0 := by
  constructor
  · intro h
    have := hr y
    simp [ratio, h] at this
    linarith
  · intro h
    have := hr y
    simp [ratio, h] at this
    linarith

section Sums

variable [Fintype Y]

-- If both laws charge every answer, the mean of `r` under the old law is `1`.
private theorem sum_mul_ratio {q p : PMF Y} (hq : ∀ y, q y ≠ 0) :
    ∑ y, (q y).toReal * ratio q p y = 1 := by
  rw [← sum_toReal_eq_one p]
  refine sum_congr rfl fun y _ => ?_
  have := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
  rw [ratio]
  field_simp

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- An integral under a probability mass function on a finite set is a weighted sum.
private theorem integral_pmf (q : PMF Y) (f : Y → ℝ) :
    ∫ y, f y ∂q.toMeasure = ∑ y, (q y).toReal * f y := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]

-- A variance under a probability mass function on a finite set.
private theorem variance_pmf (q : PMF Y) (f : Y → ℝ) :
    Var[f; q.toMeasure] = ∑ y, (q y).toReal * f y ^ 2 - (∑ y, (q y).toReal * f y) ^ 2 := by
  rw [variance_eq_integral (measurable_of_countable f).aemeasurable]
  simp only [integral_pmf]
  set m := ∑ y, (q y).toReal * f y
  have h1 := sum_toReal_eq_one q
  have e : ∀ y, (q y).toReal * (f y - m) ^ 2 =
      (q y).toReal * f y ^ 2 - 2 * m * ((q y).toReal * f y) + m ^ 2 * (q y).toReal := by
    intro y; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
  ring

-- The mean of `-log r` is the divergence.
private theorem sum_neg_log {q p : PMF Y} (hp : ∀ y, p y ≠ 0) :
    ∑ y, (q y).toReal * -Real.log (ratio q p y) = (klDiv q.toMeasure p.toMeasure).toReal :=
  sum_mul_neg_log_div_eq_toReal_klDiv fun y h => absurd h (hp y)

-- The mean of `r - 1 - log r` is the divergence.
private theorem sum_klEstimate {q p : PMF Y} (hq : ∀ y, q y ≠ 0) (hp : ∀ y, p y ≠ 0) :
    ∑ y, (q y).toReal * klEstimate q p y = (klDiv q.toMeasure p.toMeasure).toReal :=
  ((sum_mul_klEstimate_le fun y h => absurd h (hp y)).2).2 fun y h => absurd h (hq y)

end Sums

section Results

variable [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **For two probability mass functions $q$ and $p$ on a finite set that charge every answer, with
$r = p/q$, the estimates $-\log r$ and $r - 1 - \log r$ both have the mean $\mathrm{KL}(q \,\|\, p)$
under $q$, the second is nonnegative, and the first is negative at some answer when $p \ne q$.** Let
$q$ and $p$ be probability mass functions on a finite set of answers, the old and the new law, with
the samples drawn from $q$, and let $r(y) = p(y)/q(y)$. Let
$\mathrm{KL} = \sum_y q(y) \log(q(y)/p(y))$ be the Kullback–Leibler divergence
$\mathrm{KL}(q \,\|\, p)$ of their laws, taken as a real number. Means and variances are taken under
$q$, and $\log$ is the natural logarithm. Suppose that $q(y) \neq 0$ and $p(y) \neq 0$ for every
answer $y$. Then:

1. the per-token estimate $u - \log u - 1$ with $u = p/q$ equals $r - 1 - \log r$ at every answer;
2. $E[-\log r] = \mathrm{KL}$;
3. $E[r - 1 - \log r] = \mathrm{KL}$;
4. $r - 1 - \log r \ge 0$ at every answer;
5. if $q \ne p$, then $-\log r(y) < 0$ for some answer $y$.

Source: items 2 to 4 are in J. Schulman, *Approximating KL Divergence*, blog note, 2020 (not read;
unverified): $E_q[-\log r] = \mathrm{KL}$, the estimate $r - 1 - \log r$ is unbiased because $E_q
r = 1$, and it is nonnegative because $\log x \le x - 1$; items 3 and 4 are also stated for the
per-token estimate of the KL penalty of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang,
M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models*, arXiv preprint, 2024, arXiv:2402.03300v3, §4.1.1, equation (4) (not read;
unverified)][shao2024deepseekmath], which cites that note, for responses that both distributions
charge. Item 1 rewrites the same estimate. Item 5 follows from $E_q r = 1$ and $p \ne q$. -/
theorem same_mean {q p : PMF Y} (hq : ∀ y, q y ≠ 0) (hp : ∀ y, p y ≠ 0) :
    (∀ y, klEstimate q p y = ratio q p y - 1 - Real.log (ratio q p y)) ∧
      ∫ y, -Real.log (ratio q p y) ∂q.toMeasure = (klDiv q.toMeasure p.toMeasure).toReal ∧
      ∫ y, klEstimate q p y ∂q.toMeasure = (klDiv q.toMeasure p.toMeasure).toReal ∧
      (∀ y, 0 ≤ klEstimate q p y) ∧
      (q ≠ p → ∃ y, -Real.log (ratio q p y) < 0) := by
  have := Fintype.ofFinite Y
  refine ⟨fun y => by unfold klEstimate ratio; ring, by rw [integral_pmf]; exact sum_neg_log hp,
    by rw [integral_pmf]; exact sum_klEstimate hq hp,
    fun y => klEstimate_nonneg (hq y) (hp y), fun hne => ?_⟩
  by_contra hall
  have hall' : ∀ y, 0 ≤ -Real.log (ratio q p y) := fun y => not_lt.1 (not_exists.1 hall y)
  have hr1 : ∀ y, ratio q p y ≤ 1 := fun y => le_of_not_gt fun h => by
    have := Real.log_pos h
    linarith [hall' y]
  have hsum : ∑ y, (q y).toReal * (1 - ratio q p y) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_toReal_eq_one, sum_mul_ratio hq, sub_self]
  have hzero := (sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (hr1 y))).1 hsum
  apply hne
  refine PMF.ext fun y => (ratio_eq_one_iff (hq y)).1 ?_
  have h := hzero y (mem_univ y)
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)).ne'
  · linarith

/-- **For two probability mass functions $q$ and $p$ on a finite set with $|r - 1| \le c < 1$ at
every answer, where $r = p/q$, the variance of $-\log r$ under $q$ is at least
$(2(1 - c)/(1 + c)^2)\,\mathrm{KL} - \mathrm{KL}^2$, while the variance of $r - 1 - \log r$ is at
most its mean square, which is at most $(c^2/(2(1 - c)))\,\mathrm{KL}$, where
$\mathrm{KL} = \mathrm{KL}(q \,\|\, p)$.** Let $q$ and $p$ be probability mass functions on a finite
set of answers, the old and the new law, with the samples drawn from $q$, and let
$r(y) = p(y)/q(y)$. Let $\mathrm{KL} = \sum_y q(y) \log(q(y)/p(y))$ be the Kullback–Leibler
divergence $\mathrm{KL}(q \,\|\, p)$ of their laws, taken as a real number. Means and variances are
taken under $q$, and $\log$ is the natural logarithm. Let $c < 1$ with $|r(y) - 1| \le c$ for every
answer $y$; then both laws charge every answer. Then:

1. $(2(1 - c)/(1 + c)^2)\,\mathrm{KL} - \mathrm{KL}^2 \le \mathrm{Var}(-\log r)$;
2. $\mathrm{Var}(r - 1 - \log r) \le E[(r - 1 - \log r)^2]$;
3. $E[(r - 1 - \log r)^2] \le (c^2/(2(1 - c)))\,\mathrm{KL}$.

Source: derived here; the estimate $r - 1 - \log r$ is that of J. Schulman, *Approximating KL
Divergence*, blog note, 2020 (not read; unverified), and the per-token estimate of the KL penalty of
[Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
*DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv
preprint, 2024, arXiv:2402.03300v3, §4.1.1, equation (4) (not read;
unverified)][shao2024deepseekmath], which cites that note. -/
theorem variance_bounds {q p : PMF Y} {c : ℝ} (hc : c < 1) (hr : ∀ y, |ratio q p y - 1| ≤ c) :
    2 * (1 - c) / (1 + c) ^ 2 * (klDiv q.toMeasure p.toMeasure).toReal -
        (klDiv q.toMeasure p.toMeasure).toReal ^ 2 ≤
      Var[fun y => -Real.log (ratio q p y); q.toMeasure] ∧
      Var[klEstimate q p; q.toMeasure] ≤ ∫ y, klEstimate q p y ^ 2 ∂q.toMeasure ∧
      ∫ y, klEstimate q p y ^ 2 ∂q.toMeasure ≤
        c ^ 2 / (2 * (1 - c)) * (klDiv q.toMeasure p.toMeasure).toReal := by
  have := Fintype.ofFinite Y
  have hq : ∀ y, q y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).1
  have hp : ∀ y, p y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).2
  have hw : ∀ y, 0 ≤ (q y).toReal := fun y => ENNReal.toReal_nonneg
  set KL := (klDiv q.toMeasure p.toMeasure).toReal with hKL
  have hc' : 0 < 1 - c := by linarith
  have hB : ∀ y, klEstimate q p y = ratio q p y - 1 - Real.log (ratio q p y) := fun y => by
    unfold klEstimate ratio; ring
  -- `r - 1 - log r ≤ (r - 1)² / (2 (1 - c))` at every answer
  have hBle : ∀ y, klEstimate q p y ≤ (ratio q p y - 1) ^ 2 / (2 * (1 - c)) := fun y => by
    rw [hB]; exact log_ge_sub_one_sub_sq hc (hr y)
  have hB0 : ∀ y, 0 ≤ klEstimate q p y := fun y => klEstimate_nonneg (hq y) (hp y)
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_pmf, sum_neg_log hp]
    have hχ : 2 * (1 - c) * KL ≤ ∑ y, (q y).toReal * (ratio q p y - 1) ^ 2 := by
      rw [hKL, ← sum_klEstimate hq hp, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hBle y) (hw y)
      rw [mul_div_assoc'] at this
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hlog : (∑ y, (q y).toReal * (ratio q p y - 1) ^ 2) / (1 + c) ^ 2 ≤
        ∑ y, (q y).toReal * (-Real.log (ratio q p y)) ^ 2 := by
      rw [sum_div]
      refine sum_le_sum fun y _ => ?_
      rw [mul_div_assoc, neg_sq]
      exact mul_le_mul_of_nonneg_left (sq_div_le_sq_log hc (hr y)) (hw y)
    have h1 : 2 * (1 - c) / (1 + c) ^ 2 * KL ≤
        (∑ y, (q y).toReal * (ratio q p y - 1) ^ 2) / (1 + c) ^ 2 := by
      rw [div_mul_eq_mul_div, mul_comm _ KL, ← mul_assoc, mul_comm KL]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [variance_pmf, integral_pmf]
    nlinarith [sq_nonneg (∑ y, (q y).toReal * klEstimate q p y)]
  · rw [integral_pmf, hKL, ← sum_klEstimate hq hp, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have hsq : (ratio q p y - 1) ^ 2 ≤ c ^ 2 := by
      have := hr y
      have h0 : 0 ≤ c := (abs_nonneg _).trans this
      nlinarith [abs_le.1 this, sq_abs (ratio q p y - 1)]
    have h2 : klEstimate q p y ≤ c ^ 2 / (2 * (1 - c)) :=
      (hBle y).trans (div_le_div_of_nonneg_right hsq (by positivity))
    have h3 : klEstimate q p y ^ 2 ≤ c ^ 2 / (2 * (1 - c)) * klEstimate q p y := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h2 (hB0 y)
    nlinarith [mul_le_mul_of_nonneg_left h3 (hw y)]

-- The mean of `n ≥ 1` independent values `f(Z_k)`, each `Z_k` of law `q`, has variance
-- `Var[f; q] / n`.
private theorem variance_mean_of_samples {q : PMF Y} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → Y}
    (hZ : ∀ k, HasLaw (Z k) q.toMeasure P) (hind : iIndepFun Z P) (f : Y → ℝ) :
    Var[fun ω => (∑ k, f (Z k ω)) / n; P] = Var[f; q.toMeasure] / n := by
  have := Fintype.ofFinite Y
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfm : Measurable f := measurable_of_countable f
  have hP : IsProbabilityMeasure P := (hZ ⟨0, hn⟩).isProbabilityMeasure_iff.2 inferInstance
  have hLp : ∀ k, MemLp (fun ω => f (Z k ω)) 2 P := fun k =>
    MemLp.of_bound (hfm.comp_aemeasurable (hZ k).aemeasurable).aestronglyMeasurable
      (∑ y, |f y|) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _) (mem_univ _))
  have hVar : ∀ k, Var[fun ω => f (Z k ω); P] = Var[f; q.toMeasure] := fun k => by
    have h := variance_map (μ := P) (X := f) (Y := Z k) hfm.aemeasurable (hZ k).aemeasurable
    rw [(hZ k).map_eq] at h
    exact h.symm
  have h := MathlibExt.Probability.variance_sample_mean (X := fun k ω => f (Z k ω)) hLp
    (hind.comp (fun _ => f) fun _ => hfm) hVar
  simpa [Fintype.card_fin] using h

/-- **For two different probability mass functions $q$ and $p$ on a finite set with $|r - 1| \le c <
1$ at every answer, where $r = p/q$, a number $\tau > 0$ and $n \ge 1$ independent samples of $q$,
if the mean of $-\log r$ over the samples has variance at most $(\tau\,\mathrm{KL})^2$, then $n \ge
(2(1 - c)/(1 + c)^2)/(\tau^2\,\mathrm{KL}) - 1/\tau^2$, while $n \ge c^2/(2(1 -
c)\tau^2\,\mathrm{KL})$ is enough for the mean of $r - 1 - \log r$ over the samples to have variance
at most $(\tau\,\mathrm{KL})^2$, where $\mathrm{KL} = \mathrm{KL}(q \,\|\, p)$.** Let $q$ and $p$ be
probability mass functions on a finite set of answers, the old and the new law, with the samples
drawn from $q$, and let $r(y) = p(y)/q(y)$. Let $\mathrm{KL} = \sum_y q(y) \log(q(y)/p(y))$ be the
Kullback–Leibler divergence $\mathrm{KL}(q \,\|\, p)$ of their laws, taken as a real number. The
logarithm is natural. Let $c < 1$ with $|r(y) - 1| \le c$ for every answer $y$, suppose $q \ne p$,
and let $\tau > 0$. Let $Z_1, \dots, Z_n$, with $n \ge 1$, be independent random answers on a
measure space, each with the law $q$, and let $\bar A$ and $\bar B$ be the means of $-\log r(Z_k)$
and of $r(Z_k) - 1 - \log r(Z_k)$ over $k$. The variances of these means are taken on that measure
space. Then:

1. if $\mathrm{Var}(\bar A) \le (\tau\,\mathrm{KL})^2$, then
   $(2(1 - c)/(1 + c)^2)/(\tau^2\,\mathrm{KL}) - 1/\tau^2 \le n$;
2. if $c^2/(2(1 - c)\tau^2\,\mathrm{KL}) \le n$, then
   $\mathrm{Var}(\bar B) \le (\tau\,\mathrm{KL})^2$.

Source: derived here; the estimate $r - 1 - \log r$ is that of J. Schulman, *Approximating KL
Divergence*, blog note, 2020 (not read; unverified), and the per-token estimate of the KL penalty of
[Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
*DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv
preprint, 2024, arXiv:2402.03300v3, §4.1.1, equation (4) (not read;
unverified)][shao2024deepseekmath], which cites that note; the divergence of two different laws is
positive by the information inequality: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, Cambridge University Press, 2025, Theorem 2.3 (information inequality) (not read;
unverified). -/
theorem samples_needed {q p : PMF Y} {c τ : ℝ} (hc : c < 1) (hr : ∀ y, |ratio q p y - 1| ≤ c)
    (hpq : q ≠ p) (hτ : 0 < τ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {Z : Fin n → Ω → Y} (hZ : ∀ k, HasLaw (Z k) q.toMeasure P)
    (hind : iIndepFun Z P) :
    (Var[fun ω => (∑ k, -Real.log (ratio q p (Z k ω))) / n; P] ≤
        (τ * (klDiv q.toMeasure p.toMeasure).toReal) ^ 2 →
      2 * (1 - c) / (1 + c) ^ 2 / (τ ^ 2 * (klDiv q.toMeasure p.toMeasure).toReal) -
        1 / τ ^ 2 ≤ n) ∧
      (c ^ 2 / (2 * (1 - c) * τ ^ 2 * (klDiv q.toMeasure p.toMeasure).toReal) ≤ n →
        Var[fun ω => (∑ k, klEstimate q p (Z k ω)) / n; P] ≤
          (τ * (klDiv q.toMeasure p.toMeasure).toReal) ^ 2) := by
  have := Fintype.ofFinite Y
  have hq : ∀ y, q y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).1
  have hp : ∀ y, p y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).2
  obtain ⟨hA, hB1, hB2⟩ := variance_bounds hc hr
  have hKL : 0 < (klDiv q.toMeasure p.toMeasure).toReal :=
    ENNReal.toReal_pos (klDiv_toMeasure_eq_zero_iff.not.2 hpq)
      (klDiv_ne_top (toMeasure_absolutelyContinuous fun y h => absurd h (hp y))
        Integrable.of_finite)
  set KL := (klDiv q.toMeasure p.toMeasure).toReal
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : 0 < 1 - c := by linarith
  have hmA := variance_mean_of_samples hn hZ hind (fun y => -Real.log (ratio q p y))
  have hmB := variance_mean_of_samples hn hZ hind (klEstimate q p)
  rw [hmA, hmB]
  constructor
  · intro h
    rw [div_le_iff₀ hn'] at h
    have e : 2 * (1 - c) / (1 + c) ^ 2 / (τ ^ 2 * KL) - 1 / τ ^ 2 =
        (2 * (1 - c) / (1 + c) ^ 2 * KL - KL ^ 2) / (τ ^ 2 * KL ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  · intro h
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hn']
    have h2 : c ^ 2 / (2 * (1 - c)) * KL ≤ (τ * KL) ^ 2 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **For two different probability mass functions $q$ and $p$ on a finite set with
$|r - 1| \le c < 1$ at every answer, where $r = p/q$, every estimate $-\log r + \beta(r - 1)$ has
the mean $\mathrm{KL}(q \,\|\, p)$ under $q$, its variance is least exactly at
$\beta^* = E[(r - 1)\log r]/E[(r - 1)^2]$, and $1/(1 + c) \le \beta^* \le 1/(1 - c)$.** Let $q$ and
$p$ be probability mass functions on a finite set of answers, the old and the new law, with the
samples drawn from $q$, and let $r(y) = p(y)/q(y)$. Let $\mathrm{KL} = \sum_y q(y) \log(q(y)/p(y))$
be the Kullback–Leibler divergence $\mathrm{KL}(q \,\|\, p)$ of their laws, taken as a real number.
Means and variances are taken under $q$, and $\log$ is the natural logarithm. Let $c < 1$ with
$|r(y) - 1| \le c$ for every answer $y$, suppose $q \ne p$, and let $\beta$ be a real number. Write
$\beta^* = E[(r - 1)\log r]/E[(r - 1)^2]$, where $E[(r - 1)^2] > 0$. Then:

1. $E[-\log r + \beta(r - 1)] = \mathrm{KL}$;
2. $\beta$ minimizes $b \mapsto \mathrm{Var}(-\log r + b(r - 1))$ over all real $b$ if and only if
   $\beta = \beta^*$;
3. $1/(1 + c) \le \beta^*$;
4. $\beta^* \le 1/(1 - c)$.

Source: item 1 is in J. Schulman, *Approximating KL Divergence*, blog note, 2020 (not read;
unverified), which shows that $-\log r + \lambda(r - 1)$ is unbiased for every $\lambda$; items 1
and 2 specialize the preservation of the mean and the optimal coefficient for one control variate,
with the target $-\log r$ and the control $1 - r$ of mean $0$: Art B. Owen, *Monte Carlo Theory,
Methods and Examples*, book draft, 2013, chapter 8, §8.9, p. 29 (not read; unverified). Derived
here: the bounds in items 3 and 4, with their proofs. -/
theorem best_correction {q p : PMF Y} {c : ℝ} (hc : c < 1) (hr : ∀ y, |ratio q p y - 1| ≤ c)
    (hpq : q ≠ p) (β : ℝ) :
    ∫ y, (-Real.log (ratio q p y) + β * (ratio q p y - 1)) ∂q.toMeasure =
        (klDiv q.toMeasure p.toMeasure).toReal ∧
      (IsMinOn (fun b => Var[fun y => -Real.log (ratio q p y) + b * (ratio q p y - 1);
          q.toMeasure]) Set.univ β ↔
        β = (∫ y, (ratio q p y - 1) * Real.log (ratio q p y) ∂q.toMeasure) /
          ∫ y, (ratio q p y - 1) ^ 2 ∂q.toMeasure) ∧
      1 / (1 + c) ≤ (∫ y, (ratio q p y - 1) * Real.log (ratio q p y) ∂q.toMeasure) /
          ∫ y, (ratio q p y - 1) ^ 2 ∂q.toMeasure ∧
      (∫ y, (ratio q p y - 1) * Real.log (ratio q p y) ∂q.toMeasure) /
          ∫ y, (ratio q p y - 1) ^ 2 ∂q.toMeasure ≤ 1 / (1 - c) := by
  have := Fintype.ofFinite Y
  have hq : ∀ y, q y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).1
  have hp : ∀ y, p y ≠ 0 := fun y => (ne_zero_of_ratio hc hr y).2
  have hw : ∀ y, 0 ≤ (q y).toReal := fun y => ENNReal.toReal_nonneg
  have hc' : 0 < 1 - c := by linarith
  have hmean1 : ∑ y, (q y).toReal * (ratio q p y - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_toReal_eq_one, sum_mul_ratio hq, sub_self]
  -- the sum of the weighted squares `(r - 1)²` is positive
  have hS : 0 < ∑ y, (q y).toReal * (ratio q p y - 1) ^ 2 := by
    obtain ⟨y, hy⟩ : ∃ y, q y ≠ p y := not_forall.1 fun h => hpq (PMF.ext h)
    have hne : ratio q p y - 1 ≠ 0 := sub_ne_zero.2 fun h => hy ((ratio_eq_one_iff (hq y)).1 h)
    have hsq : 0 < (ratio q p y - 1) ^ 2 := by
      rw [← sq_abs]; exact sq_pos_of_pos (abs_pos.2 hne)
    exact sum_pos' (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) ⟨y, mem_univ y,
      mul_pos (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)) hsq⟩
  set S := ∑ y, (q y).toReal * (ratio q p y - 1) ^ 2 with hSdef
  set T := ∑ y, (q y).toReal * ((ratio q p y - 1) * Real.log (ratio q p y)) with hTdef
  simp only [integral_pmf]
  rw [← hSdef, ← hTdef]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ y, (q y).toReal * (-Real.log (ratio q p y) + β * (ratio q p y - 1)) =
        (q y).toReal * -Real.log (ratio q p y) + β * ((q y).toReal * (ratio q p y - 1)) :=
      fun y => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hmean1, mul_zero, add_zero]
    exact sum_neg_log hp
  · set f : Y → ℝ := fun y => -Real.log (ratio q p y)
    set h : Y → ℝ := fun y => 1 - ratio q p y
    have hf : MemLp f 2 q.toMeasure := MemLp.of_discrete
    have hh : MemLp h 2 q.toMeasure := MemLp.of_discrete
    have hmh : ∑ y, (q y).toReal * h y = 0 := by
      simp only [h, mul_sub, mul_one, sum_sub_distrib, sum_toReal_eq_one, sum_mul_ratio hq,
        sub_self]
    have hvar : Var[h; q.toMeasure] = S := by
      rw [variance_pmf, hmh, zero_pow two_ne_zero, sub_zero, hSdef]
      exact sum_congr rfl fun y _ => by simp only [h]; ring
    have hcov : cov[f, h; q.toMeasure] = T := by
      unfold covariance
      simp only [integral_pmf, hmh, sub_zero]
      have e : ∀ y, (q y).toReal * ((f y - ∑ x, (q x).toReal * f x) * h y) =
          (q y).toReal * ((ratio q p y - 1) * Real.log (ratio q p y)) -
            (∑ x, (q x).toReal * f x) * ((q y).toReal * h y) := fun y => by
        simp only [f, h]; ring
      simp only [e, sum_sub_distrib, ← mul_sum, hmh, mul_zero, sub_zero, hTdef]
    have hfun : (fun b => Var[MathlibExt.Probability.ControlVariate.adjusted f h 0 b;
        q.toMeasure]) = fun b => Var[fun y => -Real.log (ratio q p y) + b * (ratio q p y - 1);
          q.toMeasure] := by
      funext b
      congr 1
      funext y
      simp only [MathlibExt.Probability.ControlVariate.adjusted, f, h]
      ring
    have key := MathlibExt.Probability.ControlVariate.isMinOn_variance_adjusted_iff hf hh
      (hvar ▸ hS) 0 β
    rw [hfun, hcov, hvar] at key
    exact key
  · rw [le_div_iff₀ hS, one_div, inv_mul_eq_div, hSdef, hTdef, sum_div]
    refine sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sq_div_le_mul_log hc (hr y)).1 (hw y)
  · rw [div_le_iff₀ hS, one_div, inv_mul_eq_div, hSdef, hTdef, sum_div]
    refine sum_le_sum fun y _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sq_div_le_mul_log hc (hr y)).2 (hw y)

/-! ### Two answers -/

/-- **For the probability mass functions $q = (1/2, 1/2)$ and $p = ((1 + x)/2, (1 - x)/2)$ on two
answers, with $|x| < 1$, the divergence $\mathrm{KL}(q \,\|\, p)$ is $-\log(1 - x^2)/2$, the
variance of $-\log r$ under $q$ is $a^2$ and that of $r - 1 - \log r$ is $(a - x)^2$, where
$r = p/q$ and $a = \log((1 + x)/(1 - x))/2$.** Let $|x| < 1$, let $q$ give the probability $1/2$ to
each of the answers true and false, and let $p$ give the probability $(1 + x)/2$ to true and
$(1 - x)/2$ to false; then $r = 1 + x$ at true and $r = 1 - x$ at false. With the natural logarithm,
means and variances under $q$, and $\mathrm{KL} = \sum_y q(y) \log(q(y)/p(y))$:

1. $\mathrm{KL} = -\log(1 - x^2)/2$;
2. $\mathrm{Var}(-\log r) = (\log((1 + x)/(1 - x))/2)^2$;
3. $\mathrm{Var}(r - 1 - \log r) = (\log((1 + x)/(1 - x))/2 - x)^2$.

Source: derived here; the estimate $r - 1 - \log r$ is that of J. Schulman, *Approximating KL
Divergence*, blog note, 2020 (not read; unverified), and the per-token estimate of the KL penalty of
[Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
*DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv
preprint, 2024, arXiv:2402.03300v3, §4.1.1, equation (4) (not read;
unverified)][shao2024deepseekmath], which cites that note. -/
theorem two_answers {x : ℝ} (hx : |x| < 1) {q p : PMF Bool} (hq : ∀ b, q b = 1 / 2)
    (hpt : p true = ENNReal.ofReal ((1 + x) / 2))
    (hpf : p false = ENNReal.ofReal ((1 - x) / 2)) :
    (klDiv q.toMeasure p.toMeasure).toReal = -(Real.log (1 - x ^ 2) / 2) ∧
      Var[fun y => -Real.log (ratio q p y); q.toMeasure] =
        (Real.log ((1 + x) / (1 - x)) / 2) ^ 2 ∧
      Var[klEstimate q p; q.toMeasure] = (Real.log ((1 + x) / (1 - x)) / 2 - x) ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hq' : ∀ b, (q b).toReal = 1 / 2 := fun b => by rw [hq b]; norm_num
  have hpt' : (p true).toReal = (1 + x) / 2 := by
    rw [hpt, ENNReal.toReal_ofReal (by linarith)]
  have hpf' : (p false).toReal = (1 - x) / 2 := by
    rw [hpf, ENNReal.toReal_ofReal (by linarith)]
  have hrt : ratio q p true = 1 + x := by rw [ratio, hpt', hq']; field_simp
  have hrf : ratio q p false = 1 - x := by rw [ratio, hpf', hq']; field_simp
  have hqne : ∀ b, q b ≠ 0 := fun b => by rw [hq b]; norm_num
  have hpne : ∀ b, p b ≠ 0 := fun b => by
    cases b
    · rw [hpf]
      exact (ENNReal.ofReal_pos.2 (by linarith : (0 : ℝ) < (1 - x) / 2)).ne'
    · rw [hpt]
      exact (ENNReal.ofReal_pos.2 (by linarith : (0 : ℝ) < (1 + x) / 2)).ne'
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div h1.ne' h2.ne'
  have hB : ∀ y, klEstimate q p y = ratio q p y - 1 - Real.log (ratio q p y) :=
    (same_mean hqne hpne).1
  refine ⟨?_, ?_, ?_⟩
  · rw [← (same_mean hqne hpne).2.1, integral_pmf, Fintype.sum_bool, hq', hq', hrt, hrf,
      show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.log_mul h1.ne' h2.ne']
    ring
  · rw [variance_pmf, Fintype.sum_bool, Fintype.sum_bool, hq', hq', hrt, hrf, hlog]
    ring
  · rw [variance_pmf, Fintype.sum_bool, Fintype.sum_bool, hq', hq', hB, hB, hrt, hrf, hlog]
    ring

end Results

end Cslib.MachineLearning.VerifiableRewards.KLEstimateVariance
