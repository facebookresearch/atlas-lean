/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout
import MathlibExt.Analysis.MonotonePowerSumInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Success rates of attempts stopped at the first success

Each question is attempted until the first right answer, at most $m$ times. Two summaries are
usual: all right answers divided by all attempts, or the average over the questions of the share of
right answers among the attempts of the question. Does either give the mean success probability of
the model?

A question answered right with probability $p$ at each independent attempt gives, after the
attempts stop, the success $S \in \{0, 1\}$ and the number of attempts $N \le m$. The questions
have weights $\omega \ge 0$ of sum $1$ and success probabilities $0 < p \le 1$.

* `stoppedMean`: the mean $E_{p,m}[f]$ of a function of the number of wrong attempts.
* `success`, `attempts`: the success $S$ and the number of attempts $N$.
* `stopped_law`: for $0 < p \le 1$ the weights have sum $1$, and $E_{p,m}[f]$ is the mean of
  $f(\min(G, m))$ for the number $G$ of failures before the first success.
* `one_question`: $E[S] = 1 - (1 - p)^m$, $E[N] = \sum_{k<m}(1 - p)^k$ and
  $E[S/N] = \sum_{k<m} p(1 - p)^k/(k + 1)$, so $E[S]/E[N] = p$ for $p \le 1$ and $m \ge 1$.
* `ratio_of_means`: for weights $\omega \ge 0$ of sum $1$ and $0 < p \le 1$, the total of the mean
  successes divided by the total of the mean numbers of attempts, $\rho_m$, lies for $m \ge 1$
  between the harmonic mean $1/\sum \omega/p$ and the mean $\sum \omega p$, is the mean for $m = 1$,
  does not increase with $m \ge 1$, tends to the harmonic mean, and for $m \ge 2$ is the mean
  exactly when all questions of positive weight have the same $p$.
* `mean_of_fractions`: for weights $\omega \ge 0$ and $0 < p \le 1$, the weighted sum $\varphi_m$ of
  the mean shares $E[S/N]$ is $\sum \omega p$ for $m = 1$, at least $\sum \omega p$ for $m \ge 1$,
  does not decrease with $m$, and for $m \ge 2$ equals $\sum \omega p$ exactly when $p = 1$ on every
  question of positive weight; for one question with $0 < q < 1$ the mean share tends to
  $-q \log q/(1 - q)$.
* `first_attempt`: for $m \ge 1$ the success of the first attempt has the mean $p$, and it is the
  only score of the stopped attempts of one question with the mean $p$ for every $0 < p < 1$.
* `two_questions`: two questions of weight $1/2$ with $p = 9/10$ and $p = 1/10$.

**Reading.** Stopping at the first success can save attempts compared with always making $m$
attempts, but then in general neither usual summary gives the mean success probability. Fix a cap
$m \ge 1$. In independent repetitions, draw a question from the distribution $\omega$ and make fresh
independent attempts with its success probability, stopping at the first success or at the cap. By
the law of large numbers, all right answers divided by all attempts converges to $\rho_m$, the ratio
of the mean successes to the mean attempts, and the average of the shares of right answers among the
attempts converges to $\varphi_m$, the weighted mean of the expected shares (not formalized); the
finite-sample values need not equal these limits. At every positive sample size, the expected
average of the individual shares is exactly $\varphi_m$, whereas the expectation of all right
answers divided by all attempts need not equal $\rho_m$. For $m \ge 2$, $\rho_m$ is strictly below
the weighted mean $\sum \omega p$ unless the success probabilities are the same on all questions of
positive weight, since the harder questions get more attempts on average, and it tends to the
weighted harmonic mean as the cap grows. For $m \ge 2$, $\varphi_m$ is strictly above the weighted
mean unless every question of positive weight has success probability one: the first attempt alone
already gives the mean $p$, and a first right answer at attempt $k \ge 2$ adds its share $1/k$. The
success of the first attempt has the right mean. With two questions of weight $1/2$ and success
probabilities $9/10$ and $1/10$, of mean $1/2$, $\rho_m$ and $\varphi_m$ are about $0.393$ and
$0.545$ for $m = 2$, about $0.231$ and $0.588$ for $m = 8$, and tend to $0.18$ and to about $0.602$
(decimals not formalized). Not claimed: the expectation of all right answers divided by all attempts
in a finite sample, confidence intervals, dependent attempts, other stopping rules.
-/

@[expose] public section

namespace MathlibExt.Probability.SuccessRateOfStoppedAttempts

open Finset Filter Topology

/-- **Mean over attempts stopped at the first success.** For a real number $p$, a number $m \ge 0$
and a real function $f$ on the natural numbers, let
$E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$. For $0 \le p \le 1$ it is the mean
of $f(I)$, where $I$ is the number of wrong attempts when independent attempts, each right with
probability $p$, stop at the first right answer or after $m$ attempts: $I = i < m$ with probability
$p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$.

Source: introduced here. -/
noncomputable def stoppedMean (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, p * (1 - p) ^ j * f j + (1 - p) ^ m * f m

/-- **Success of attempts stopped at the first success.** For numbers $m$ and $i$, $S_m(i) = 1$ if
$i < m$ and $S_m(i) = 0$ otherwise: when the attempts stop after $i$ wrong attempts, the question
was answered right exactly when $i < m$.

Source: introduced here. -/
noncomputable def success (m j : ℕ) : ℝ :=
  if j < m then 1 else 0

/-- **Number of attempts stopped at the first success.** For numbers $m$ and $i$,
$N_m(i) = \min(i + 1, m)$: after $i < m$ wrong attempts the right answer is attempt $i + 1$, and
after $m$ wrong attempts the attempts stop.

Source: introduced here. -/
noncomputable def attempts (m j : ℕ) : ℝ :=
  ((min (j + 1) m : ℕ) : ℝ)

/-! ### One question -/

-- The weights of the stopped attempts on the successes sum to `1 - (1 - p)^m`.
private theorem sum_weights (p : ℝ) (m : ℕ) :
    ∑ i ∈ range m, p * (1 - p) ^ i = 1 - (1 - p) ^ m := by
  have h := geom_sum_mul (1 - p) m
  rw [← mul_sum]
  have e : p * ∑ i ∈ range m, (1 - p) ^ i = -((∑ i ∈ range m, (1 - p) ^ i) * (1 - p - 1)) := by
    ring
  rw [e, h]
  ring

-- The stopped mean of a constant.
private theorem stoppedMean_const (p : ℝ) (m : ℕ) (c : ℝ) :
    stoppedMean p m (fun _ => c) = c := by
  rw [stoppedMean, ← sum_mul, sum_weights]
  ring

-- The mean success.
private theorem stoppedMean_success (p : ℝ) (m : ℕ) :
    stoppedMean p m (success m) = 1 - (1 - p) ^ m := by
  rw [stoppedMean, success, ite_eq_right (lt_irrefl m), mul_zero, add_zero, ← sum_weights]
  exact sum_congr rfl fun i hi => by rw [success, ite_eq_left (mem_range.1 hi), mul_one]

-- The mean number of attempts.
private theorem stoppedMean_attempts (p : ℝ) (m : ℕ) :
    stoppedMean p m (attempts m) = ∑ k ∈ range m, (1 - p) ^ k := by
  have h : ∀ n : ℕ, ∑ i ∈ range n, p * (1 - p) ^ i * ((i : ℝ) + 1) + (1 - p) ^ n * n =
      ∑ k ∈ range n, (1 - p) ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ← ih]
      push_cast
      ring
  rw [stoppedMean, ← h m]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [attempts, min_eq_left (by omega)]
    push_cast
    ring
  · rw [attempts, min_eq_right (by omega)]

-- The mean share of right answers among the attempts.
private theorem stoppedMean_share (p : ℝ) (m : ℕ) :
    stoppedMean p m (fun j => success m j / attempts m j) =
      ∑ i ∈ range m, p * (1 - p) ^ i / (i + 1) := by
  rw [stoppedMean, success, ite_eq_right (lt_irrefl m), zero_div, mul_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [success, ite_eq_left this, attempts, min_eq_left (by omega)]
  push_cast
  ring

-- The mean of the success of the first attempt.
private theorem stoppedMean_first (p : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    stoppedMean p m (fun j => if j = 0 then 1 else 0) = p := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [stoppedMean, sum_range_succ', ite_eq_right (Nat.succ_ne_zero n)]
  simp

/-- **For $0 < p \le 1$ and every cap $m$, the weights $p(1 - p)^i$, $i < m$, and $(1 - p)^m$ have
sum $1$, and the mean over attempts stopped at the first success or after $m$ attempts is the mean
of $f(\min(G, m))$, where $G$ is the number of failures before the first success of independent
attempts.** For a real number $p$, a number $m \ge 0$ and a real function $f$ on the natural
numbers, let $E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$. For $0 \le p \le 1$
it is the mean of $f(I)$, where $I$ is the number of wrong attempts when independent attempts, each
right with probability $p$, stop at the first right answer or after $m$ attempts: $I = i < m$ with
probability $p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$. Let $0 < p \le 1$ and let $G$
have the law with $P(G = n) = (1 - p)^n p$ for every $n \ge 0$. Then:

1. $E_{p,m}[1] = 1$;
2. $E_{p,m}[f] = E[f(\min(G, m))]$.

Source: derived here. -/
theorem stopped_law (p : unitInterval) (hp : p ≠ 0) (m : ℕ) (f : ℕ → ℝ) :
    stoppedMean p m (fun _ => 1) = 1 ∧
      stoppedMean p m f = ∫ n, f (min n m) ∂ProbabilityTheory.geometricMeasure p := by
  refine ⟨stoppedMean_const _ _ 1, ?_⟩
  rw [ProbabilityTheory.integral_geometricMeasure hp]
  simp only [smul_eq_mul]
  set C := ∑ i ∈ range (m + 1), |f i|
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have hsum := (ProbabilityTheory.hasSum_one_geometricMeasure hp).summable
  have hS : Summable fun n : ℕ => (1 - (p : ℝ)) ^ n * p * f (min n m) := by
    refine Summable.of_norm_bounded (hsum.mul_right C) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 n) p.2.1)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hq0 n) p.2.1)
    exact single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _)
      (mem_range.2 (by omega))
  rw [← hS.sum_add_tsum_nat_add m]
  have htail : ∑' k : ℕ, (1 - (p : ℝ)) ^ (k + m) * p * f (min (k + m) m) =
      (1 - p) ^ m * f m := by
    have e : ∀ k : ℕ, (1 - (p : ℝ)) ^ (k + m) * p * f (min (k + m) m) =
        ((1 - p) ^ m * f m) * ((1 - p) ^ k * p) := fun k => by
      rw [min_eq_right (by omega), pow_add]
      ring
    simp only [e]
    rw [tsum_mul_left, (ProbabilityTheory.hasSum_one_geometricMeasure hp).tsum_eq, mul_one]
  rw [htail, stoppedMean]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [min_eq_left (by have := mem_range.1 hi; omega)]
  ring

/-- **For a real number $p$ and a cap $m$, the stopped means of the success, of the number of
attempts and of the share of right answers among the attempts are $1 - (1 - p)^m$,
$\sum_{k<m}(1 - p)^k$ and $\sum_{k<m} p(1 - p)^k/(k + 1)$, and for $p \le 1$ and $m \ge 1$ the first
divided by the second is $p$.** For a real number $p$, a number $m \ge 0$ and a real function $f$ on
the natural numbers, let $E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$. For
$0 \le p \le 1$ it is the mean of $f(I)$, where $I$ is the number of wrong attempts when independent
attempts, each right with probability $p$, stop at the first right answer or after $m$ attempts:
$I = i < m$ with probability $p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$. Let $S(i) = 1$
for $i < m$ and $S(m) = 0$, the success, and $N(i) = \min(i + 1, m)$, the number of attempts. Then:

1. $E_{p,m}[S] = 1 - (1 - p)^m$;
2. $E_{p,m}[N] = \sum_{k=0}^{m-1} (1 - p)^k$;
3. $E_{p,m}[S/N] = \sum_{k=0}^{m-1} p(1 - p)^k/(k + 1)$;
4. if $p \le 1$ and $m \ge 1$, then $E_{p,m}[S]/E_{p,m}[N] = p$.

Source: derived here. -/
theorem one_question (p : ℝ) (m : ℕ) :
    stoppedMean p m (success m) = 1 - (1 - p) ^ m ∧
      stoppedMean p m (attempts m) = ∑ k ∈ range m, (1 - p) ^ k ∧
      stoppedMean p m (fun j => success m j / attempts m j) =
        ∑ k ∈ range m, p * (1 - p) ^ k / (k + 1) ∧
      (p ≤ 1 → 1 ≤ m → stoppedMean p m (success m) / stoppedMean p m (attempts m) = p) := by
  refine ⟨stoppedMean_success p m, stoppedMean_attempts p m, stoppedMean_share p m,
    fun hp hm => ?_⟩
  rw [stoppedMean_success, stoppedMean_attempts, ← sum_weights, ← mul_sum]
  have hpos : 0 < ∑ k ∈ range m, (1 - p) ^ k := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ']
    have : 0 ≤ ∑ k ∈ range n, (1 - p) ^ (k + 1) :=
      sum_nonneg fun k _ => pow_nonneg (by linarith) _
    simp only [pow_zero]
    linarith
  field_simp

/-! ### All attempts together -/

-- The mean number of attempts `a_m(p) = ∑_{k<m} (1 - p)^k`.
private noncomputable def meanAttempts (m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ range m, (1 - p) ^ k

-- The mean success is `p` times the mean number of attempts.
private theorem one_sub_pow_eq (m : ℕ) (p : ℝ) : 1 - (1 - p) ^ m = p * meanAttempts m p := by
  rw [meanAttempts, mul_sum, sum_weights]

-- For `m ≥ 1` and `p ≤ 1`, the mean number of attempts is at least `1`.
private theorem one_le_meanAttempts {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : p ≤ 1) :
    1 ≤ meanAttempts m p := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [meanAttempts, sum_range_succ']
  have : 0 ≤ ∑ k ∈ range n, (1 - p) ^ (k + 1) := sum_nonneg fun k _ => pow_nonneg (by linarith) _
  simp only [pow_zero]
  linarith

-- The mean number of attempts does not increase with `p ≤ 1`.
private theorem meanAttempts_anti (m : ℕ) {p p' : ℝ} (h : p ≤ p') (hp' : p' ≤ 1) :
    meanAttempts m p' ≤ meanAttempts m p :=
  sum_le_sum fun k _ => pow_le_pow_left₀ (by linarith) (by linarith) k

-- For `m ≥ 2`, the mean number of attempts decreases strictly with `p ≤ 1`.
private theorem meanAttempts_strict {m : ℕ} (hm : 2 ≤ m) {p p' : ℝ} (h : p < p') (hp' : p' ≤ 1) :
    meanAttempts m p' < meanAttempts m p := by
  refine sum_lt_sum (fun k _ => pow_le_pow_left₀ (by linarith) (by linarith) k)
    ⟨1, mem_range.2 (by omega), ?_⟩
  simp only [pow_one]
  linarith

-- The mean success `p a_m(p) = 1 - (1 - p)^m` does not decrease with `p ≤ 1`.
private theorem mul_meanAttempts_mono (m : ℕ) {p p' : ℝ} (h : p ≤ p') (hp' : p' ≤ 1) :
    p * meanAttempts m p ≤ p' * meanAttempts m p' := by
  rw [← one_sub_pow_eq, ← one_sub_pow_eq]
  linarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - p') (by linarith : 1 - p' ≤ 1 - p) m]

-- For `p ≤ p' ≤ 1`, `(1 - p')^m a_m(p) ≤ (1 - p)^m a_m(p')`.
private theorem cross_le (m : ℕ) {p p' : ℝ} (h : p ≤ p') (hp' : p' ≤ 1) :
    (1 - p') ^ m * meanAttempts m p ≤ (1 - p) ^ m * meanAttempts m p' := by
  rw [meanAttempts, meanAttempts, mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.1 hk
  have h0 : (0 : ℝ) ≤ 1 - p' := by linarith
  have h1 : 1 - p' ≤ 1 - p := by linarith
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  rw [pow_add, pow_add]
  have := pow_le_pow_left₀ h0 h1 j
  have hk0 : 0 ≤ (1 - p') ^ k * (1 - p) ^ k :=
    mul_nonneg (pow_nonneg h0 k) (pow_nonneg (h0.trans h1) k)
  nlinarith [mul_le_mul_of_nonneg_left this hk0]

-- The ratio of the means, written with `a_m`.
private theorem ratio_eq {ι : Type*} [Fintype ι] (ω p : ι → ℝ) (m : ℕ) :
    (∑ x, ω x * stoppedMean (p x) m (success m)) / ∑ x, ω x * stoppedMean (p x) m (attempts m) =
      (∑ x, ω x * (p x * meanAttempts m (p x))) / ∑ x, ω x * meanAttempts m (p x) := by
  simp only [stoppedMean_success, stoppedMean_attempts, one_sub_pow_eq, meanAttempts]

/-- **For finitely many questions with weights $\omega \ge 0$ of sum $1$ and success probabilities
$0 < p \le 1$, each attempted until the first right answer and at most $m$ times, the total of the
mean successes divided by the total of the mean numbers of attempts lies for $m \ge 1$ between the
harmonic mean $1/\sum \omega/p$ and the mean $\sum \omega p$, equals the mean for $m = 1$, does not
increase with $m \ge 1$, tends to the harmonic mean, and for $m \ge 2$ equals the mean exactly when
all questions of positive weight have the same success probability.** Let $\omega$ and $p$ be real
functions on a finite set of questions, the weights and the success probabilities. Suppose that
$\omega(x) \ge 0$, $\sum_x \omega(x) = 1$ and $0 < p(x) \le 1$ for every question $x$. For a real
number $p$, a number $m \ge 0$ and a real function $f$ on the natural numbers, let
$E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$. For $0 \le p \le 1$ it is the mean
of $f(I)$, where $I$ is the number of wrong attempts when independent attempts, each right with
probability $p$, stop at the first right answer or after $m$ attempts: $I = i < m$ with probability
$p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$. Let $S(i) = 1$ for $i < m$ and $S(m) = 0$,
the success, and $N(i) = \min(i + 1, m)$, the number of attempts. For every cap $m$ let
$\rho_m = \sum_x \omega(x) E_{p(x),m}[S] / \sum_x \omega(x) E_{p(x),m}[N]$. Then:

1. for every $m \ge 1$, $1/\sum_x \omega(x)/p(x) \le \rho_m \le \sum_x \omega(x) p(x)$;
2. $\rho_1 = \sum_x \omega(x) p(x)$;
3. for every $m \ge 1$, $\rho_{m+1} \le \rho_m$;
4. $\rho_m \to 1/\sum_x \omega(x)/p(x)$ as $m \to \infty$;
5. for every $m \ge 2$, $\rho_m = \sum_x \omega(x) p(x)$ if and only if $p(x) = p(y)$ for all
   questions $x$ and $y$ with $\omega(x) \ne 0$ and $\omega(y) \ne 0$.

Source: derived here. -/
theorem ratio_of_means {ι : Type*} [Fintype ι] {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (hp0 : ∀ x, 0 < p x) (hp1 : ∀ x, p x ≤ 1) :
    let ρ : ℕ → ℝ := fun m => (∑ x, ω x * stoppedMean (p x) m (success m)) /
      ∑ x, ω x * stoppedMean (p x) m (attempts m)
    (∀ m, 1 ≤ m → 1 / ∑ x, ω x / p x ≤ ρ m ∧ ρ m ≤ ∑ x, ω x * p x) ∧
      ρ 1 = ∑ x, ω x * p x ∧
      (∀ m, 1 ≤ m → ρ (m + 1) ≤ ρ m) ∧
      Tendsto ρ atTop (𝓝 (1 / ∑ x, ω x / p x)) ∧
      ∀ m, 2 ≤ m → (ρ m = ∑ x, ω x * p x ↔ ∀ x y, ω x ≠ 0 → ω y ≠ 0 → p x = p y) := by
  intro ρ
  have hρ : ∀ m, ρ m = (∑ x, ω x * (p x * meanAttempts m (p x))) /
      ∑ x, ω x * meanAttempts m (p x) := fun m => ratio_eq ω p m
  set A : ℕ → ℝ := fun m => ∑ x, ω x * (p x * meanAttempts m (p x)) with hA
  set C : ℕ → ℝ := fun m => ∑ x, ω x * meanAttempts m (p x) with hC
  have hCpos : ∀ m, 1 ≤ m → 0 < C m := fun m hm => by
    have : ∑ x, ω x * 1 ≤ C m :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (one_le_meanAttempts hm (hp1 x)) (hω x)
    simp only [mul_one, hω1] at this
    linarith
  have hH : 0 < ∑ x, ω x / p x := by
    have : ∑ x, ω x ≤ ∑ x, ω x / p x := sum_le_sum fun x _ => by
      rw [le_div_iff₀ (hp0 x)]
      exact mul_le_of_le_one_right (hω x) (hp1 x)
    linarith
  -- the upper bound, by Chebyshev's sum inequality with weights
  have hup : ∀ m, 1 ≤ m → A m ≤ (∑ x, ω x * p x) * C m := fun m hm => by
    have hmono : MonovaryOn p (fun x => -meanAttempts m (p x)) (univ : Finset ι) := by
      intro i _ j _ hij
      by_contra hji
      push Not at hji
      have := meanAttempts_anti m hji.le (hp1 i)
      simp only at hij
      linarith
    have h := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      (fun x _ => hω x)
    simp only [mul_neg, sum_neg_distrib, hω1, one_mul] at h
    have e : ∑ x, ω x * p x * meanAttempts m (p x) = A m :=
      sum_congr rfl fun x _ => by ring
    rw [e] at h
    linarith
  -- the lower bound, by the same inequality
  have hlow : ∀ m, C m ≤ A m * ∑ x, ω x / p x := fun m => by
    have hmono : MonovaryOn (fun x => p x * meanAttempts m (p x)) (fun x => -(1 / p x))
        (univ : Finset ι) := by
      intro i _ j _ hij
      simp only [neg_lt_neg_iff] at hij
      rw [one_div_lt_one_div (hp0 j) (hp0 i)] at hij
      exact mul_meanAttempts_mono m hij.le (hp1 j)
    have h := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      (fun x _ => hω x)
    simp only [mul_neg, sum_neg_distrib, hω1, one_mul] at h
    have e1 : ∑ x, ω x * (p x * meanAttempts m (p x)) * (1 / p x) = C m :=
      sum_congr rfl fun x _ => by field_simp [(hp0 x).ne']
    have e2 : ∑ x, ω x * (1 / p x) = ∑ x, ω x / p x := sum_congr rfl fun x _ => by ring
    rw [e1, e2] at h
    linarith
  refine ⟨fun m hm => ⟨?_, ?_⟩, ?_, fun m hm => ?_, ?_, fun m hm => ?_⟩
  · rw [hρ, div_le_div_iff₀ hH (hCpos m hm), one_mul]
    change C m ≤ A m * ∑ x, ω x / p x
    exact hlow m
  · rw [hρ, div_le_iff₀ (hCpos m hm)]
    exact hup m hm
  · rw [hρ]
    simp [meanAttempts, hω1]
  · -- one more attempt is a mediant with a smaller ratio
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ x, ω x * (p x * (1 - p x) ^ m) := ⟨_, rfl⟩
    obtain ⟨D, hDd⟩ : ∃ D, D = ∑ x, ω x * (1 - p x) ^ m := ⟨_, rfl⟩
    have hD : 0 ≤ D := hDd ▸ sum_nonneg fun x _ =>
      mul_nonneg (hω x) (pow_nonneg (by linarith [hp1 x]) _)
    have hA1 : A (m + 1) = A m + B := by
      simp only [hA, hB, meanAttempts, sum_range_succ]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have hC1 : C (m + 1) = C m + D := by
      simp only [hC, hDd, meanAttempts, sum_range_succ]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have hkey : B * C m ≤ A m * D := by
      have hapos : ∀ x, 0 < meanAttempts m (p x) := fun x =>
        lt_of_lt_of_le one_pos (one_le_meanAttempts hm (hp1 x))
      have hmono : MonovaryOn p (fun x => -((1 - p x) ^ m / meanAttempts m (p x)))
          (univ : Finset ι) := by
        intro i _ j _ hij
        by_contra hji
        push Not at hji
        simp only [neg_lt_neg_iff] at hij
        have hc := cross_le m hji.le (hp1 i)
        rw [div_lt_div_iff₀ (hapos j) (hapos i)] at hij
        linarith
      have h := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul
        (w := fun x => ω x * meanAttempts m (p x)) hmono
        (fun x _ => mul_nonneg (hω x) (hapos x).le)
      simp only [mul_neg, sum_neg_distrib] at h
      have e1 : ∑ x, ω x * meanAttempts m (p x) * p x = A m :=
        sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, ω x * meanAttempts m (p x) * ((1 - p x) ^ m / meanAttempts m (p x)) =
          ∑ x, ω x * (1 - p x) ^ m :=
        sum_congr rfl fun x _ => by field_simp [(hapos x).ne']
      have e3 : ∑ x, ω x * meanAttempts m (p x) * p x * ((1 - p x) ^ m / meanAttempts m (p x)) =
          ∑ x, ω x * (p x * (1 - p x) ^ m) :=
        sum_congr rfl fun x _ => by field_simp [(hapos x).ne']
      rw [e1, e2, e3] at h
      rw [hB, hDd]
      linarith
    rw [hρ, hρ]
    change A (m + 1) / C (m + 1) ≤ A m / C m
    rw [hA1, hC1, div_le_div_iff₀ (by linarith [hCpos m hm]) (hCpos m hm)]
    nlinarith
  · -- the limit: the mean successes tend to `1` and the mean numbers of attempts to `1 / p`
    have hS : ∀ x, Tendsto (fun m : ℕ => stoppedMean (p x) m (success m)) atTop (𝓝 1) := by
      intro x
      simp only [stoppedMean_success]
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hp1 x] : (0 : ℝ) ≤ 1 - p x)
        (by linarith [hp0 x])
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    have hN : ∀ x, Tendsto (fun m : ℕ => stoppedMean (p x) m (attempts m)) atTop
        (𝓝 (1 / p x)) := by
      intro x
      simp only [stoppedMean_attempts]
      have h := (hasSum_geometric_of_lt_one (by linarith [hp1 x] : (0 : ℝ) ≤ 1 - p x)
        (by linarith [hp0 x])).tendsto_sum_nat
      rwa [sub_sub_cancel, ← one_div] at h
    have hnum := tendsto_finsetSum univ fun x _ => (hS x).const_mul (ω x)
    have hden := tendsto_finsetSum univ fun x _ => (hN x).const_mul (ω x)
    simp only [mul_one, hω1] at hnum
    have e : ∑ x, ω x * (1 / p x) = ∑ x, ω x / p x := sum_congr rfl fun x _ => by ring
    rw [e] at hden
    exact hnum.div hden hH.ne'
  · -- equality exactly when all questions of positive weight have the same `p`
    have hm1 : 1 ≤ m := by omega
    set P := ∑ x, ω x * p x with hP
    have hP1 : P ≤ 1 := by
      have : P ≤ ∑ x, ω x * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp1 x) (hω x)
      simpa [hω1] using this
    obtain ⟨x₀, hx₀⟩ : ∃ x, ω x ≠ 0 := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      simp [h] at hω1
    rw [hρ]
    change A m / C m = P ↔ _
    rw [div_eq_iff (hCpos m hm1).ne']
    constructor
    · intro heq
      -- a sum of nonpositive terms that vanishes
      set T : ι → ℝ := fun x =>
        ω x * ((p x - P) * (meanAttempts m (p x) - meanAttempts m P)) with hT
      have hTle : ∀ x, T x ≤ 0 := fun x => by
        refine mul_nonpos_of_nonneg_of_nonpos (hω x) ?_
        rcases le_total P (p x) with h | h
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (by linarith [meanAttempts_anti m h (hp1 x)])
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (by linarith [meanAttempts_anti m h hP1])
      have hTsum : ∑ x, T x = 0 := by
        have e : ∑ x, T x = A m - P * C m - meanAttempts m P * (P - P * ∑ x, ω x) := by
          simp only [hT, hA, hC, hP, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
        rw [e, hω1, heq]
        ring
      have hT0 := (sum_eq_zero_iff_of_nonpos fun x _ => hTle x).1 hTsum
      have hall : ∀ x, ω x ≠ 0 → p x = P := fun x hx => by
        have h := hT0 x (mem_univ x)
        simp only [hT, mul_eq_zero, hx, false_or] at h
        rcases h with h | h
        · linarith
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [meanAttempts_strict hm hlt hP1]
          · linarith [meanAttempts_strict hm hlt (hp1 x)]
      exact fun x y hx hy => (hall x hx).trans (hall y hy).symm
    · intro h
      have hc : ∀ x, ω x * p x = ω x * p x₀ := fun x => by
        by_cases hx : ω x = 0
        · simp [hx]
        · rw [h x x₀ hx hx₀]
      have hPc : P = p x₀ := by
        rw [hP, sum_congr rfl fun x _ => hc x, ← sum_mul, hω1, one_mul]
      have hAc : A m = p x₀ * C m := by
        simp only [hA, hC, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, hc x]
        ring
      rw [hAc, hPc]

/-! ### The average of the shares -/

-- The mean share of one question with one more attempt.
private theorem share_succ (q : ℝ) (m : ℕ) :
    stoppedMean q (m + 1) (fun j => success (m + 1) j / attempts (m + 1) j) =
      stoppedMean q m (fun j => success m j / attempts m j) + q * (1 - q) ^ m / (m + 1) := by
  rw [stoppedMean_share, stoppedMean_share, sum_range_succ]

-- With one attempt the mean share is `q`.
private theorem share_one (q : ℝ) :
    stoppedMean q 1 (fun j => success 1 j / attempts 1 j) = q := by
  rw [stoppedMean_share]
  simp

-- For `0 ≤ q ≤ 1` and `m ≥ 1`, the mean share is `q` plus a nonnegative sum.
private theorem share_eq_add {q : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    stoppedMean q m (fun j => success m j / attempts m j) =
      q + ∑ k ∈ range (m - 1), q * (1 - q) ^ (k + 1) / ((k : ℝ) + 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [stoppedMean_share, sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one, pow_zero, mul_one, CharP.cast_eq_zero, zero_add, div_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- **For finitely many questions with weights $\omega \ge 0$ and success probabilities
$0 < p \le 1$, each attempted until the first right answer and at most $m$ times, the weighted sum
of the mean shares of right answers among the attempts equals $\sum \omega p$ for $m = 1$, is at
least $\sum \omega p$ for $m \ge 1$, does not decrease with $m$, and for $m \ge 2$ equals
$\sum \omega p$ exactly when $p = 1$ on every question of positive weight; for one question with
$0 < q < 1$ the mean share tends to $-q \log q/(1 - q)$.** Let $\omega$ and $p$ be real functions on
a finite set of questions, the weights and the success probabilities. Suppose that $\omega(x) \ge 0$
and $0 < p(x) \le 1$ for every question $x$. For a real number $p$, a number $m \ge 0$ and a real
function $f$ on the natural numbers, let
$E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$. For $0 \le p \le 1$ it is the mean
of $f(I)$, where $I$ is the number of wrong attempts when independent attempts, each right with
probability $p$, stop at the first right answer or after $m$ attempts: $I = i < m$ with probability
$p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$. Let $S(i) = 1$ for $i < m$ and $S(m) = 0$,
the success, and $N(i) = \min(i + 1, m)$, the number of attempts. For every cap $m$ let
$\varphi_m = \sum_x \omega(x) E_{p(x),m}[S/N]$. Then:

1. $\varphi_1 = \sum_x \omega(x) p(x)$;
2. for every $m \ge 1$, $\sum_x \omega(x) p(x) \le \varphi_m$;
3. for every $m$, $\varphi_m \le \varphi_{m+1}$;
4. for every $m \ge 2$, $\varphi_m = \sum_x \omega(x) p(x)$ if and only if $p(x) = 1$ for every
   question $x$ with $\omega(x) \ne 0$;
5. for every $0 < q < 1$, $E_{q,m}[S/N] \to -q \log q/(1 - q)$ as $m \to \infty$, with the natural
   logarithm.

Source: derived here. -/
theorem mean_of_fractions {ι : Type*} [Fintype ι] {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hp0 : ∀ x, 0 < p x) (hp1 : ∀ x, p x ≤ 1) :
    let φ : ℕ → ℝ := fun m =>
      ∑ x, ω x * stoppedMean (p x) m (fun j => success m j / attempts m j)
    φ 1 = ∑ x, ω x * p x ∧
      (∀ m, 1 ≤ m → ∑ x, ω x * p x ≤ φ m) ∧
      (∀ m, φ m ≤ φ (m + 1)) ∧
      (∀ m, 2 ≤ m → (φ m = ∑ x, ω x * p x ↔ ∀ x, ω x ≠ 0 → p x = 1)) ∧
      ∀ q : ℝ, 0 < q → q < 1 →
        Tendsto (fun m => stoppedMean q m (fun j => success m j / attempts m j)) atTop
          (𝓝 (-(q * Real.log q) / (1 - q))) := by
  intro φ
  -- the extra terms are nonnegative
  have hrest : ∀ x m, 0 ≤ ∑ k ∈ range (m - 1), p x * (1 - p x) ^ (k + 1) / ((k : ℝ) + 2) :=
    fun x m => sum_nonneg fun k _ => div_nonneg (mul_nonneg (hp0 x).le
      (pow_nonneg (by linarith [hp1 x]) _)) (by positivity)
  refine ⟨?_, fun m hm => ?_, fun m => ?_, fun m hm => ?_, fun q hq0 hq1 => ?_⟩
  · exact sum_congr rfl fun x _ => by rw [share_one]
  · refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hω x)
    rw [share_eq_add hm]
    linarith [hrest x m]
  · refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hω x)
    rw [share_succ]
    have : 0 ≤ p x * (1 - p x) ^ m / ((m : ℝ) + 1) :=
      div_nonneg (mul_nonneg (hp0 x).le (pow_nonneg (by linarith [hp1 x]) _)) (by positivity)
    linarith
  · have hm1 : 1 ≤ m := by omega
    have e : φ m - ∑ x, ω x * p x = ∑ x, ω x *
        ∑ k ∈ range (m - 1), p x * (1 - p x) ^ (k + 1) / ((k : ℝ) + 2) := by
      simp only [φ, share_eq_add hm1, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    constructor
    · intro h x hx
      have hz : ∑ x, ω x * ∑ k ∈ range (m - 1), p x * (1 - p x) ^ (k + 1) / ((k : ℝ) + 2) = 0 := by
        rw [← e, h, sub_self]
      have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hω x) (hrest x m)).1 hz x
        (mem_univ x)
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 hx
      · -- the first extra term `p (1 - p) / 2` vanishes
        obtain ⟨n, hn⟩ : ∃ n, m - 1 = n + 1 := ⟨m - 2, by omega⟩
        rw [hn, sum_range_succ'] at h0
        have hfirst : 0 ≤ p x * (1 - p x) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 2) :=
          div_nonneg (mul_nonneg (hp0 x).le (pow_nonneg (by linarith [hp1 x]) _)) (by norm_num)
        have hothers : 0 ≤ ∑ k ∈ range n,
            p x * (1 - p x) ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 2) :=
          sum_nonneg fun k _ => div_nonneg (mul_nonneg (hp0 x).le
            (pow_nonneg (by linarith [hp1 x]) _)) (by positivity)
        have h1 : p x * (1 - p x) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 2) = 0 := by linarith
        simp only [zero_add, pow_one, Nat.cast_zero, div_eq_zero_iff, mul_eq_zero] at h1
        rcases h1 with (h1 | h1) | h1
        · exact absurd h1 (hp0 x).ne'
        · linarith
        · norm_num at h1
    · intro h
      rw [← sub_eq_zero, e]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : ω x = 0
      · rw [hx, zero_mul]
      · rw [h x hx]
        simp
  · -- the series of `(1 - q)^(k + 1) / (k + 1)`
    have habs : |1 - q| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tendsto_sum_nat.const_mul (q / (1 - q))
    rw [sub_sub_cancel] at h
    have e : (fun m => stoppedMean q m (fun j => success m j / attempts m j)) =
        fun m => q / (1 - q) * ∑ i ∈ range m, (1 - q) ^ (i + 1) / ((i : ℝ) + 1) := by
      funext m
      rw [stoppedMean_share, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp [(by linarith : (1 - q) ≠ 0)]
      ring
    rw [e]
    convert h using 2
    field_simp [(by linarith : (1 - q) ≠ 0)]

/-! ### The first attempt alone -/

-- The stopped mean is the payment polynomial of a capped first-success experiment evaluated at
-- the failure rate.
private theorem stoppedMean_eq_payment (p : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    stoppedMean p m g =
      (MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout.payment m g).eval (1 - p) := by
  induction m generalizing g with
  | zero => simp [stoppedMean, MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout.payment]
  | succ n ih =>
    rw [MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout.payment]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← ih, stoppedMean, stoppedMean, sum_range_succ']
    simp only [pow_succ, pow_zero, mul_one]
    rw [mul_add, mul_sum]
    have e : ∀ i ∈ range n, p * ((1 - p) ^ i * (1 - p)) * g (i + 1) =
        (1 - p) * (p * (1 - p) ^ i * g (i + 1)) := fun i _ => by ring
    rw [sum_congr rfl e]
    ring

/-- **For a cap $m \ge 1$, the success of the first attempt has the stopped mean $q$ for every real
$q$, so that its weighted sum over questions is $\sum \omega p$, and a score of the stopped attempts
has the stopped mean $q$ for every $0 < q < 1$ exactly when it is $1$ for a right first attempt and
$0$ for every other way to stop.** Let $\omega$ and $p$ be real functions on a finite set of
questions, the weights and the success probabilities. For a real number $q$, a number $m \ge 0$ and
a real function $f$ on the natural numbers, let
$E_{q,m}[f] = \sum_{i=0}^{m-1} q(1 - q)^i f(i) + (1 - q)^m f(m)$. For $0 \le q \le 1$ it is the mean
of $f(I)$, where $I$ is the number of wrong attempts when independent attempts, each right with
probability $q$, stop at the first right answer or after $m$ attempts: $I = i < m$ with probability
$q(1 - q)^i$, and $I = m$ with probability $(1 - q)^m$. A score is a real function $g$ on the
numbers of wrong attempts; let $g_1(i) = 1$ for $i = 0$ and $g_1(i) = 0$ otherwise, the success of
the first attempt. Let $m \ge 1$. Then:

1. $E_{q,m}[g_1] = q$ for every real $q$;
2. $\sum_x \omega(x) E_{p(x),m}[g_1] = \sum_x \omega(x) p(x)$;
3. for every score $g$, $E_{q,m}[g] = q$ for every $0 < q < 1$ if and only if $g(i) = g_1(i)$ for
   every $i \le m$.

Source: derived here. -/
theorem first_attempt {ι : Type*} [Fintype ι] (ω p : ι → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∀ q : ℝ, stoppedMean q m (fun j => if j = 0 then 1 else 0) = q) ∧
      ∑ x, ω x * stoppedMean (p x) m (fun j => if j = 0 then 1 else 0) = ∑ x, ω x * p x ∧
      ∀ g : ℕ → ℝ, (∀ q ∈ Set.Ioo (0 : ℝ) 1, stoppedMean q m g = q) ↔
        ∀ j ≤ m, g j = if j = 0 then 1 else 0 := by
  refine ⟨fun q => stoppedMean_first q hm,
    sum_congr rfl fun x _ => by rw [stoppedMean_first _ hm], fun g => ?_⟩
  rw [← ((MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout.inversion m g).2.2.2
    (by omega))]
  constructor
  · intro h q hq
    have := h (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
    rw [stoppedMean_eq_payment, sub_sub_cancel] at this
    exact this.trans (by ring)
  · intro h q hq
    have := h (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
    rw [stoppedMean_eq_payment]
    linarith

/-! ### Two questions -/

/-- **For two questions of weight $1/2$ with the success probabilities $9/10$ and $1/10$, the mean
success probability is $1/2$, while with at most two attempts the total of the mean successes
divided by the total of the mean numbers of attempts is $59/150$ and the average of the mean shares
of right answers among the attempts is $109/200$, and as the cap grows they tend to $9/50$ and to
$-(9/2)\log(9/10) - \log(1/10)/18$.** For a real number $p$, a number $m \ge 0$ and a real function
$f$ on the natural numbers, let $E_{p,m}[f] = \sum_{i=0}^{m-1} p(1 - p)^i f(i) + (1 - p)^m f(m)$.
For $0 \le p \le 1$ it is the mean of $f(I)$, where $I$ is the number of wrong attempts when
independent attempts, each right with probability $p$, stop at the first right answer or after $m$
attempts: $I = i < m$ with probability $p(1 - p)^i$, and $I = m$ with probability $(1 - p)^m$. Let
$S(i) = 1$ for $i < m$ and $S(m) = 0$, the success, and $N(i) = \min(i + 1, m)$, the number of
attempts. Let the two questions have the weights $\omega = (1/2, 1/2)$ and the success probabilities
$p = (9/10, 1/10)$, and for every cap $m$ let
$\rho_m = \sum_x \omega(x) E_{p(x),m}[S] / \sum_x \omega(x) E_{p(x),m}[N]$ and
$\varphi_m = \sum_x \omega(x) E_{p(x),m}[S/N]$. Then:

1. $\sum_x \omega(x) p(x) = 1/2$;
2. $\rho_2 = 59/150$;
3. $\varphi_2 = 109/200$;
4. $\rho_m \to 9/50$ as $m \to \infty$;
5. $\varphi_m \to -(9/2)\log(9/10) - \log(1/10)/18$ as $m \to \infty$, with the natural logarithm.

Source: derived here. -/
theorem two_questions :
    let ω : Fin 2 → ℝ := fun _ => 1 / 2
    let p : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let ρ : ℕ → ℝ := fun m => (∑ x, ω x * stoppedMean (p x) m (success m)) /
      ∑ x, ω x * stoppedMean (p x) m (attempts m)
    let φ : ℕ → ℝ := fun m =>
      ∑ x, ω x * stoppedMean (p x) m (fun j => success m j / attempts m j)
    ∑ x, ω x * p x = 1 / 2 ∧ ρ 2 = 59 / 150 ∧ φ 2 = 109 / 200 ∧
      Tendsto ρ atTop (𝓝 (9 / 50)) ∧
      Tendsto φ atTop (𝓝 (-(9 / 2 * Real.log (9 / 10)) - Real.log (1 / 10) / 18)) := by
  intro ω p ρ φ
  have hω : ∀ x, 0 ≤ ω x := fun x => by simp [ω]
  have hω1 : ∑ x, ω x = 1 := by simp [ω]
  have hp0 : ∀ x, 0 < p x := fun x => by fin_cases x <;> simp [p]
  have hp1 : ∀ x, p x ≤ 1 := fun x => by fin_cases x <;> simp [p] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ω, p, Fin.sum_univ_two]; norm_num
  · simp only [ρ, Fin.sum_univ_two, stoppedMean_success, stoppedMean_attempts, ω, p]
    simp [sum_range_succ]
    norm_num
  · simp only [φ, Fin.sum_univ_two, stoppedMean_share, ω, p]
    simp [sum_range_succ]
    norm_num
  · have h := (ratio_of_means hω hω1 hp0 hp1).2.2.2.1
    have e : 1 / ∑ x, ω x / p x = 9 / 50 := by
      simp [ω, p, Fin.sum_univ_two]
      norm_num
    rw [e] at h
    exact h
  · have hlim : ∀ x, Tendsto (fun m => stoppedMean (p x) m (fun j => success m j / attempts m j))
        atTop (𝓝 (-(p x * Real.log (p x)) / (1 - p x))) := fun x =>
      (mean_of_fractions hω hp0 hp1).2.2.2.2 (p x) (hp0 x)
        (by fin_cases x <;> simp [p] <;> norm_num)
    have h := tendsto_finsetSum univ fun x _ => (hlim x).const_mul (ω x)
    convert h using 2
    simp only [Fin.sum_univ_two, ω, p]
    simp
    norm_num
    ring

end MathlibExt.Probability.SuccessRateOfStoppedAttempts
