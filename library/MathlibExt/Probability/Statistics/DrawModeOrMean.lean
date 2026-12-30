/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Statistics.EstimationRisk
import MathlibExt.Probability.Statistics.UncorrelatedSumVariance

/-!
# Draw, mode or mean

A judge does not know the right grade of an answer; it has a probability for each grade. It can
report one grade drawn from these probabilities, the most likely grade, or the mean grade. Which
report is best? The judge is called calibrated when the right grade is distributed according to the
judge's probabilities. All the results are about known laws of grades.

* `fixed_report`: for a right grade with mean $\mu$ and variance $v$, a fixed report $r$ has mean
  squared error $v + (\mu - r)^2$; the mean is the only best report, and $r$ has an error below $2v$
  exactly when $(\mu - r)^2 < v$.
* `average_of_draws`: for $n \ge 1$ reports uncorrelated with each other and with the right grade,
  with the same mean and variance $v$, their average has mean squared error $(1 + 1/n)v$; one such
  report, uncorrelated with the right grade, has $2v$.
* `mean_order`: for nondecreasing grades and weights with the same total, if $q$ puts at least as
  much weight as $p$ on the grades from each grade on, then the mean under $p$ is at most the mean
  under $q$, with equality only for $p = q$ when the grades increase strictly.
* `mode_can_reverse`: on the grades $1, 2, 3$ the law $(0, 11/20, 9/20)$ dominates
  $(3/10, 3/10, 2/5)$ in this sense and has the larger mean, but the smaller most likely grade; one
  independent draw from each puts it lower with probability $11/50$.
* `chance_of_right_grade`: for a grade $m$ of largest weight, when $p$ is the law of the right grade
  (a calibrated judge), no report drawn independently of the right grade is right more often than
  the report that is always $m$, and a draw from the judge itself is right with probability
  $\sum_i p_i^2 \le p_m$.

**Reading.** For a calibrated judge, read the probabilities of all the grades and report the mean
grade: it has the error $v$, while one draw with the mean $\mu$ and the variance $v$, uncorrelated
with the right grade, has $2v$, and the average of $n \ge 1$ such draws, uncorrelated with each
other, has $(1 + 1/n)v$. The most likely grade $m$ is a fixed report, with error $v + (\mu - m)^2$;
it has a smaller error than one draw exactly when $|\mu - m| < \sqrt v$. When the probabilities of
one answer dominate those of another, the mean keeps the order of the two answers, while the most
likely grade can reverse it, and in the example one draw for each puts the better answer lower with
probability $11/50$. For a calibrated judge, no report drawn independently of the right grade is
right more often than the most likely grade, so it is a best report when a nearly right grade counts
nothing. Not claimed: that the probabilities of a language model are calibrated, grades without a
numerical meaning, reports that must be a grade, or anything about estimated probabilities.

## References

* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1)
  (not read; unverified).
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, 2017, the authors' PDF: Lemma 22.5, (i) ⇔ (iii), p. 307, for probability measures on
  $\mathbb R$ and continuous nondecreasing functions, and Section 22.2.2, p. 307, which takes the
  comparison of expectations of increasing functions as the definition on partially ordered sets
  (not read; unverified).
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press, 2003 (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, author edition of August 16, 2024, §17.3, (17.4), p. 347 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.DrawModeOrMean

open Finset MeasureTheory ProbabilityTheory

/-- **For a square-integrable right grade $Y$ with mean $\mu$ and variance $v$, a fixed report $r$
has mean squared error $v + (\mu - r)^2$, so the mean $\mu$ is the only report with the least error
$v$, and $r$ has error below $2v$ exactly when $(\mu - r)^2 < v$.** Let $Y$ be a square-integrable
real random variable on a probability space, with mean $\mu$ and variance $v$. When the judge is
calibrated, that is, when the right grade is distributed according to the judge's probabilities,
$\mu$ and $v$ are the mean and the variance of these probabilities.

1. $\mathbb{E}[(Y - r)^2] = v + (\mu - r)^2$ for every real $r$.
2. $\mathbb{E}[(Y - r)^2] = v$ if and only if $r = \mu$.
3. $\mathbb{E}[(Y - r)^2] < 2v$ if and only if $(\mu - r)^2 < v$.

Source: item 1 is the decomposition of the mean squared error into the variance and the squared
bias, in expectation form: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury,
2002, equation (7.3.1) (not read; unverified); here it is derived from
`EstimationRisk.meanSquaredError_eq_variance_add_sq_expectation_sub`. Derived here: items 2 and 3,
with their proofs. -/
theorem fixed_report {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) {μ v : ℝ} (hm : P[Y] = μ) (hv : variance Y P = v) :
    (∀ r : ℝ, ∫ ω, (Y ω - r) ^ 2 ∂P = v + (μ - r) ^ 2) ∧
    (∀ r : ℝ, ∫ ω, (Y ω - r) ^ 2 ∂P = v ↔ r = μ) ∧
    (∀ r : ℝ, ∫ ω, (Y ω - r) ^ 2 ∂P < 2 * v ↔ (μ - r) ^ 2 < v) := by
  have h1 : ∀ r : ℝ, ∫ ω, (Y ω - r) ^ 2 ∂P = v + (μ - r) ^ 2 := by
    intro r
    have h := EstimationRisk.meanSquaredError_eq_variance_add_sq_expectation_sub
      (μ := ⟨P, inferInstance⟩) (θ := r) hY
    rw [← hv, ← hm]
    exact h
  refine ⟨h1, fun r => ?_, fun r => ?_⟩
  swap
  · rw [h1]
    constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h
    have h0 : (μ - r) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0
    linarith
  · rintro rfl
    simp

/-- **For $n \ge 1$ reports $D_1, \dots, D_n$ that are uncorrelated with each other and with the
right grade $Y$, all square-integrable with mean $\mu$ and variance $v$, the average of the reports
has mean squared error $(1 + 1/n)v$ about $Y$; for one report it is $2v$.** Let $Y$ and
$D_1, \dots, D_n$ be square-integrable real random variables on a probability space, each with mean
$\mu$ and variance $v$, with $\operatorname{Cov}(Y, D_i) = 0$ for every $i$ and
$\operatorname{Cov}(D_i, D_j) = 0$ for $i \ne j$. Then

$$\mathbb{E}\Big[\Big(Y - \frac{1}{n} \sum_{i=1}^n D_i\Big)^2\Big] = \Big(1 + \frac{1}{n}\Big) v.$$

Source: derived here. -/
theorem average_of_draws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Y : Ω → ℝ} {D : Fin n → Ω → ℝ}
    (hY : MemLp Y 2 P) (hD : ∀ i, MemLp (D i) 2 P) (hYD : ∀ i, cov[Y, D i; P] = 0)
    (hDD : ∀ i j, i ≠ j → cov[D i, D j; P] = 0) {μ v : ℝ} (hmY : P[Y] = μ)
    (hmD : ∀ i, P[D i] = μ) (hvY : variance Y P = v) (hvD : ∀ i, variance (D i) P = v) :
    ∫ ω, (Y ω - (∑ i, D i ω) / n) ^ 2 ∂P = (1 + 1 / n) * v := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hS : MemLp (fun ω => ∑ i, D i ω) 2 P := memLp_finsetSum _ fun i _ => hD i
  have hA : MemLp (fun ω => (∑ i, D i ω) / n) 2 P := by
    simpa [div_eq_inv_mul] using hS.const_mul ((n : ℝ)⁻¹)
  have hZ : MemLp (fun ω => Y ω - (∑ i, D i ω) / n) 2 P := hY.sub hA
  have hvarS : variance (fun ω => ∑ i, D i ω) P = n * v := by
    simpa using Finance.VarianceAnnualization.variance_sum_eq_card_mul_of_uncorrelated hD hvD hDD
  have hvarA : variance (fun ω => (∑ i, D i ω) / n) P = v / n := by
    have : (fun ω => (∑ i, D i ω) / n) = fun ω => (n : ℝ)⁻¹ * ∑ i, D i ω := by
      funext ω
      ring
    rw [this, variance_const_mul, hvarS]
    field_simp
  have hcov : cov[Y, fun ω => (∑ i, D i ω) / n; P] = 0 := by
    rw [covariance_fun_div_right, covariance_fun_sum_right hD hY]
    simp [hYD]
  have hmeanA : P[fun ω => (∑ i, D i ω) / n] = μ := by
    rw [integral_div, integral_finsetSum _ fun i _ => (hD i).integrable one_le_two]
    simp only [hmD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvarZ : variance (fun ω => Y ω - (∑ i, D i ω) / n) P = v + v / n := by
    rw [variance_fun_sub hY hA, hcov, hvY, hvarA]
    ring
  have hmeanZ : P[fun ω => Y ω - (∑ i, D i ω) / n] = 0 := by
    rw [integral_sub (hY.integrable one_le_two) (hA.integrable one_le_two), hmY, hmeanA,
      sub_self]
  have h := variance_eq_sub hZ
  rw [hvarZ, hmeanZ] at h
  have hsq : ∫ ω, (Y ω - (∑ i, D i ω) / n) ^ 2 ∂P =
      P[(fun ω => Y ω - (∑ i, D i ω) / n) ^ 2] := rfl
  rw [hsq]
  linear_combination -h

/-- **For nondecreasing grades $x_0 \le \dots \le x_{k-1}$ and weights $p$, $q$ with the same total
such that $q$ puts at least as much weight as $p$ on the grades from $x_j$ on, for every $j$, the
mean grade under $p$ is at most that under $q$; for strictly increasing grades the two means are
equal only when $p = q$.** Let $x_0, \dots, x_{k-1}$ be the grades and $p_0, \dots, p_{k-1}$,
$q_0, \dots, q_{k-1}$ real weights on them; the mean grade under $p$ is $\sum_{i < k} x_i p_i$.
Suppose that $\sum_{i < k} p_i = \sum_{i < k} q_i$ and that
$\sum_{j \le i < k} p_i \le \sum_{j \le i < k} q_i$ for every $j$.

1. If $x_i \le x_{i+1}$ whenever $i + 1 < k$, then $\sum_{i < k} x_i p_i \le \sum_{i < k} x_i q_i$.
2. If moreover $x_i < x_{i+1}$ whenever $i + 1 < k$, then the two sums are equal if and only if
   $p_i = q_i$ for every $i < k$.

Source: for probability weights, item 1 is the case of the identity function on a finite chain of
grades of the comparison of expectations of nondecreasing functions under stochastic domination: D.
A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society,
2017, the authors' PDF: Lemma 22.5, (i) ⇔ (iii), p. 307, for probability measures on $\mathbb R$ and
continuous nondecreasing functions, and Section 22.2.2, p. 307, which takes the comparison of
expectations of increasing functions as the definition on partially ordered sets (not read;
unverified). Derived here: item 1 for weights of any sign and item 2, with their proofs. -/
theorem mean_order {k : ℕ} {x p q : ℕ → ℝ} (hx : ∀ i, i + 1 < k → x i ≤ x (i + 1))
    (hsum : ∑ i ∈ range k, p i = ∑ i ∈ range k, q i)
    (hdom : ∀ j, ∑ i ∈ Ico j k, p i ≤ ∑ i ∈ Ico j k, q i) :
    ∑ i ∈ range k, x i * p i ≤ ∑ i ∈ range k, x i * q i ∧
    ((∀ i, i + 1 < k → x i < x (i + 1)) →
      (∑ i ∈ range k, x i * p i = ∑ i ∈ range k, x i * q i ↔ ∀ i < k, p i = q i)) := by
  set T : ℕ → ℝ := fun j => ∑ i ∈ Ico j k, (q i - p i) with hT
  have hT0 : ∀ j, 0 ≤ T j := by
    intro j
    simp only [hT, Finset.sum_sub_distrib]
    linarith [hdom j]
  have htot : ∑ i ∈ range k, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have key : ∑ i ∈ range k, x i * q i - ∑ i ∈ range k, x i * p i =
      ∑ i ∈ range (k - 1), T (i + 1) * (x (i + 1) - x i) := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ i, x i * q i - x i * p i = (q i - p i) • x i := fun i => by
      rw [smul_eq_mul]
      ring
    simp only [e]
    rw [Finset.sum_range_by_parts', htot, zero_smul, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i + 1 ≤ k := by
      have := Finset.mem_range.1 hi
      omega
    have hsplit := Finset.sum_range_add_sum_Ico (fun i => q i - p i) hik
    rw [htot] at hsplit
    simp only [hT, smul_eq_mul]
    have : ∑ j ∈ range (i + 1), (q j - p j) = -∑ j ∈ Ico (i + 1) k, (q j - p j) := by
      linarith
    rw [this]
    ring
  have hterm : ∀ i ∈ range (k - 1), 0 ≤ T (i + 1) * (x (i + 1) - x i) := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact mul_nonneg (hT0 _) (sub_nonneg.2 (hx i (by omega)))
  refine ⟨by linarith [Finset.sum_nonneg hterm], fun hxs => ⟨fun heq => ?_, fun h => ?_⟩⟩
  · have hz : ∑ i ∈ range (k - 1), T (i + 1) * (x (i + 1) - x i) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hz
    have hTz : ∀ j, j < k → T j = 0 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa [hT] using htot
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h1 := hall i (Finset.mem_range.2 (by omega))
        have h2 : 0 < x (i + 1) - x i := sub_pos.2 (hxs i hj)
        exact (mul_eq_zero.1 h1).resolve_right h2.ne'
    intro i hi
    have hsucc : T i = (q i - p i) + T (i + 1) := by
      simp only [hT]
      exact Finset.sum_eq_sum_Ico_succ_bot hi _
    have hTs : T (i + 1) = 0 := by
      rcases lt_or_ge (i + 1) k with h | h
      · exact hTz _ h
      · simp only [hT]
        rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    rw [hTz i hi, hTs, add_zero] at hsucc
    linarith
  · exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- **On the grades $1, 2, 3$ the law $q = (0, 11/20, 9/20)$ puts at least as much weight as the law
$p = (3/10, 3/10, 2/5)$ on the grades from each grade on and has the larger mean, $49/20$ against
$21/10$, but its only most likely grade is $2$ while that of $p$ is $3$; with one independent draw
for each law, the draw from $q$ is lower with probability $11/50$ and equal with probability
$69/200$.** Let $x_i = i + 1$ for $i = 0, 1, 2$, and let $p$ and $q$ be the two laws, with the
weight $0$ on every index from $3$ on.

1. $p$ and $q$ are nonnegative and both sum to $1$ over $i < 3$.
2. $\sum_{j \le i < 3} p_i \le \sum_{j \le i < 3} q_i$ for every $j$.
3. $\sum_{i < 3} x_i p_i = 21/10$ and $\sum_{i < 3} x_i q_i = 49/20$.
4. $p_i < p_2$ for $i \in \{0, 1\}$ and $q_i < q_1$ for $i \in \{0, 2\}$.
5. $\sum_{i, j < 3,\ x_i < x_j} q_i p_j = 11/50$ and $\sum_{i < 3} q_i p_i = 69/200$: these are the
   probabilities that a draw from $q$ is lower than, and equal to, an independent draw from $p$.

The law $q$ has the weight $0$ on the grade $1$: the example does not need every grade to be
possible.

Source: derived here. -/
theorem mode_can_reverse :
    let x : ℕ → ℝ := fun i => i + 1
    let p : ℕ → ℝ := fun i => [3 / 10, 3 / 10, 2 / 5].getD i 0
    let q : ℕ → ℝ := fun i => [0, 11 / 20, 9 / 20].getD i 0
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i ∈ range 3, p i = 1 ∧ ∑ i ∈ range 3, q i = 1 ∧
    (∀ j, ∑ i ∈ Ico j 3, p i ≤ ∑ i ∈ Ico j 3, q i) ∧
    ∑ i ∈ range 3, x i * p i = 21 / 10 ∧ ∑ i ∈ range 3, x i * q i = 49 / 20 ∧
    (∀ i < 3, i ≠ 2 → p i < p 2) ∧ (∀ i < 3, i ≠ 1 → q i < q 1) ∧
    ∑ i ∈ range 3, ∑ j ∈ range 3, (if x i < x j then q i * p j else 0) = 11 / 50 ∧
    ∑ i ∈ range 3, ∑ j ∈ range 3, (if i = j then q i * p j else 0) = 69 / 200 := by
  intro x p q
  have hp : ∀ i, 3 ≤ i → p i = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    simp [p]
  have hq : ∀ i, 3 ≤ i → q i = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    simp [q]
  have p0 : p 0 = 3 / 10 := rfl
  have p1 : p 1 = 3 / 10 := rfl
  have p2 : p 2 = 2 / 5 := rfl
  have q0 : q 0 = 0 := rfl
  have q1 : q 1 = 11 / 20 := rfl
  have q2 : q 2 = 9 / 20 := rfl
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, fun j => ?_, ?_, ?_, fun i hi hi2 => ?_,
    fun i hi hi1 => ?_, ?_, ?_⟩
  · rcases lt_or_ge i 3 with h | h
    · interval_cases i <;> norm_num [p0, p1, p2]
    · rw [hp i h]
  · rcases lt_or_ge i 3 with h | h
    · interval_cases i <;> norm_num [q0, q1, q2]
    · rw [hq i h]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, q0, q1, q2]
    norm_num
  · rcases lt_or_ge j 3 with h | h
    · interval_cases j <;>
        simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero] <;>
        norm_num [p0, p1, p2, q0, q1, q2]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, x]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, q0, q1, q2, x]
    norm_num
  · interval_cases i
    · rw [p0, p2]; norm_num
    · rw [p1, p2]; norm_num
    · exact absurd rfl hi2
  · interval_cases i
    · rw [q0, q1]; norm_num
    · exact absurd rfl hi1
    · rw [q2, q1]; norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, q0, q1, q2, x]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, q0, q1, q2]
    norm_num

/-- **For real weights $p$ on $k$ grades and a grade $m$ of largest weight, $\sum_i s_i p_i \le p_m$
for every law $s$ on the grades, with equality for the law at $m$; so, when $p$ is the law of the
right grade, no report drawn independently of the right grade is right more often than the most
likely grade, and a draw from $p$ itself is right with probability $\sum_i p_i^2 \le p_m$.** Let
$p_0, \dots, p_{k-1}$ be real numbers and $m < k$ with $p_i \le p_m$ for every $i < k$. When $p$ is
the law of the right grade, $\sum_{i < k} s_i p_i$ is the probability that a report drawn from the
law $s$, independently of the right grade, is right; for $s = p$ it is a draw from the judge itself.

1. $\sum_{i < k} [i = m]\, p_i = p_m$, where $[i = m]$ is $1$ if $i = m$ and $0$ otherwise.
2. For every law $s$ on the indices (nonnegative, summing to $1$ over $i < k$),
   $\sum_{i < k} s_i p_i \le p_m$.
3. If $p$ is nonnegative and sums to $1$ over $i < k$, then $\sum_{i < k} p_i^2 \le p_m$.

Source: for a law $p$, item 2 for a constant report and item 3 are cases of the optimality of the
most likely value, as for maximum a posteriori decoding: D. J. C. MacKay, *Information Theory,
Inference, and Learning Algorithms*, Cambridge University Press, 2003 (not read; unverified); Y.
Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press,
2025, author edition of August 16, 2024, §17.3, (17.4), p. 347 (not read; unverified). For a law $p$
and every law $s$, item 2 is also a case of `IsPosteriorArgmax.avgRisk_le`. Derived here: item 1 and
item 2 for real weights $p$, with their proofs. -/
theorem chance_of_right_grade {k m : ℕ} {p : ℕ → ℝ} (hm : m < k)
    (hmax : ∀ i < k, p i ≤ p m) :
    ∑ i ∈ range k, (if i = m then 1 else 0) * p i = p m ∧
    (∀ s : ℕ → ℝ, (∀ i, 0 ≤ s i) → ∑ i ∈ range k, s i = 1 →
      ∑ i ∈ range k, s i * p i ≤ p m) ∧
    ((∀ i, 0 ≤ p i) → ∑ i ∈ range k, p i = 1 → ∑ i ∈ range k, p i ^ 2 ≤ p m) := by
  -- a report drawn from a law on the grades is right at most as often as the most likely grade
  have hgen : ∀ t : ℕ → ℝ, (∀ i, 0 ≤ t i) → ∑ i ∈ range k, t i = 1 →
      ∑ i ∈ range k, t i * p i ≤ p m := by
    intro t ht ht1
    calc ∑ i ∈ range k, t i * p i ≤ ∑ i ∈ range k, t i * p m :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hmax i (Finset.mem_range.1 hi)) (ht i)
      _ = p m := by rw [← Finset.sum_mul, ht1, one_mul]
  refine ⟨?_, hgen, fun hp hp1 => ?_⟩
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range k) m p, ite_eq_left (Finset.mem_range.2 hm)]
  have := hgen p hp hp1
  simpa [sq] using this

end MathlibExt.Probability.Statistics.DrawModeOrMean
