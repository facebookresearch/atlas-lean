/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import MathlibExt.Probability.Distributions.BinomialMoments
import MathlibExt.Probability.Distributions.BinomialTail

/-!
# Sampling until successes

A model solves a hard problem with a small probability $p$. With a fixed number $n$ of attempts, the
relative standard error of the measured rate is $\sqrt{(1 - p)/(np)}$, so no $n$ is good for every
$p$. What does one get by sampling until the $k$-th success?

* `unbiased_rate`: for $k \ge 2$ and $0 < p \le 1$, with $N$ the number of independent attempts up
  to the $k$-th success, $(k - 1)/(N - 1)$ is an unbiased estimate of $p$.
* `capped_rate`: for $k \ge 2$ and a cap of $m \ge 1$ attempts, reporting $(k - 1)/(N - 1)$ when
  the $k$-th success comes within $m$ attempts, and otherwise the share of successes among the $m$
  attempts, is an unbiased estimate of $p$ (the identity holds for every real $p$).
* `share_biased_upward`: for $k \ge 1$ and $0 < p < 1$, the share $k/N$ of successful attempts has a
  mean larger than $p$.
* `relative_precision`: for $k \ge 3$ and $0 < p \le 1$, the mean squared error of $(k - 1)/(N - 1)$
  is at most $p^2(1 - p)/(k - 2)$, so its relative standard error is at most $1/\sqrt{k - 2}$
  whatever $p$.
* `fixed_attempts`: with $n$ attempts fixed in advance, the variance of the share of successes
  divided by $p^2$ is $(1 - p)/(np)$, and for $n \ge 1$ it exceeds every bound for some $p$ in
  $(0, 1)$.

**Reading.** To measure success probabilities that may be small, fix the number of successes, not
the number of attempts, and report $(k - 1)/(N - 1)$, not $k/N$. The mean number of attempts is
$k/p$, the mean of the negative binomial law of $N$; with $k = 27$ the relative standard error is at
most $1/5$ for every $p$, and for $p = 1/100$ it takes $2700$ attempts on average. With a fixed
number $n = k/p$ of attempts, when this is an integer, the relative variance is $(1 - p)/k$; here it
is at most $k/(k - 2)$ times as large for $k \ge 3$, without knowing $p$ in advance (not
formalized). For $k \ge 3$, the ratio of the mean squared error of $(k - 1)/(N - 1)$ to $p^2(1 - p)$
tends to $1/(k - 2)$ as $p \to 0$ and to $1/k$ as $p \to 1$ (not formalized). For $k \ge 2$, a cap
of $m \ge 1$ attempts keeps the estimate unbiased when the share of successes among the $m$ attempts
is reported at the cap. Not claimed: the precision with a cap, attempts that depend on each other,
optimality of the estimate, or confidence intervals.

## References

* J. B. S. Haldane, *On a method of estimating frequencies*, Biometrika 33 (1945), 222–225 (not
  read; unverified).
* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005),
  Chapter 5, "Negative Binomial Distribution", pp. 208–250 (not read; unverified), for the mean
  $k/p$.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.SamplingUntilSuccesses

open Finset ProbabilityTheory MeasureTheory
open scoped unitInterval

-- One success fewer: the weight `(k - 1)/(n - 1)` turns the law of `k` successes into `p` times
-- the law of `k - 1` successes, shifted by one attempt.
private theorem shift_one {k : ℕ} (hk : 2 ≤ k) (p : ℝ) (n : ℕ) :
    ((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n =
      p * negBinomialTrialsPMF (k - 1) p (n - 1) := by
  by_cases hn : k ≤ n
  · have hn1 : k - 1 ≤ n - 1 := by omega
    unfold negBinomialTrialsPMF
    rw [ite_eq_left hn, ite_eq_left hn1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hc := Nat.add_one_mul_choose_eq m j
    have hc' : ((m : ℝ) + 1) * (m.choose j : ℝ) =
        ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast hc
    simp only [show m + 2 - 1 = m + 1 by omega, show j + 2 - 1 = j + 1 by omega,
      show m + 1 - 1 = m by omega, show j + 1 - 1 = j by omega,
      show m + 2 - (j + 2) = m - j by omega, show m + 1 - (j + 1) = m - j by omega]
    push_cast
    have hm : (m : ℝ) + 2 - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [div_mul_eq_mul_div, div_eq_iff hm, pow_succ]
    rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, show (j : ℝ) + 2 - 1 = (j : ℝ) + 1 by ring]
    linear_combination (p ^ (j + 1) * (1 - p) ^ (m - j) * p) * hc'.symm
  · rw [negBinomialTrialsPMF_of_lt p (not_le.1 hn), negBinomialTrialsPMF_of_lt p (by omega)]
    ring

-- Two successes fewer, from the previous step applied twice.
private theorem shift_two {k : ℕ} (hk : 3 ≤ k) (p : ℝ) (n : ℕ) :
    ((k : ℝ) - 1) * ((k : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
      negBinomialTrialsPMF k p n = p ^ 2 * negBinomialTrialsPMF (k - 2) p (n - 2) := by
  by_cases hn : k ≤ n
  · have h1 := shift_one (show 2 ≤ k by omega) p n
    have h2 := shift_one (show 2 ≤ k - 1 by omega) p (n - 1)
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    have e2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [e1, e2, show k - 1 - 1 = k - 2 by omega, show n - 1 - 1 = n - 2 by omega] at h2
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hn1 : (n : ℝ) - 1 - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 1 ≠ 0 := by linarith
    calc ((k : ℝ) - 1) * ((k : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
          negBinomialTrialsPMF k p n
        = ((k : ℝ) - 1 - 1) / ((n : ℝ) - 1 - 1) *
          (((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n) := by
          rw [show (n : ℝ) - 2 = (n : ℝ) - 1 - 1 by ring,
            show (k : ℝ) - 2 = (k : ℝ) - 1 - 1 by ring]
          field_simp
      _ = p ^ 2 * negBinomialTrialsPMF (k - 2) p (n - 2) := by
          rw [h1, mul_left_comm, h2]
          ring
  · rw [negBinomialTrialsPMF_of_lt p (not_le.1 hn), negBinomialTrialsPMF_of_lt p (by omega)]
    ring

-- Shifting a sequence that vanishes at `0` by `j` places keeps its sum.
private theorem hasSum_shift {f : ℕ → ℝ} {a : ℝ} (j : ℕ) (hf : HasSum f a)
    (h0 : f 0 = 0) : HasSum (fun n => f (n - j)) a := by
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ i ∈ range j, f (i - j) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.sub_eq_zero_of_le (mem_range.1 hi).le, h0]
  simpa [hz] using hf

/-- **For $k \ge 2$ successes and $0 < p \le 1$, the estimate $(k - 1)/(N - 1)$ of the success
probability $p$ is unbiased, where $N$ is the number of attempts up to the $k$-th success.** Let $N$
be the number of independent attempts, each successful with probability $p$, up to and including the
$k$-th success, so that $N = n$ with probability $P_k(n) = \binom{n-1}{k-1} p^k (1 - p)^{n - k}$ for
$n \ge k$, and $P_k(n) = 0$ for $n < k$. Then

$$\sum_{n \ge k} \frac{k - 1}{n - 1}\, P_k(n) = p.$$

Source: derived here. Background: J. B. S. Haldane, *On a method of estimating frequencies*,
Biometrika 33 (1945), 222–225 (not read; unverified). -/
theorem unbiased_rate {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => ((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n) p := by
  have h := (hasSum_negBinomialTrialsPMF (show 1 ≤ k - 1 by omega) hp hp1).mul_left p
  rw [mul_one] at h
  have h' := hasSum_shift 1 h (by rw [negBinomialTrialsPMF_of_lt p (by omega), mul_zero])
  simpa only [shift_one hk p] using h'

-- The `r`-th success comes within `M` attempts with the weight of at least `r` successes in `M`
-- attempts, for every real `p`.
private theorem sum_range_negBinomialTrialsPMF {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (M : ℕ) :
    ∑ j ∈ range (M + 1), negBinomialTrialsPMF r p j = binomTail M r p := by
  induction M with
  | zero =>
    rw [sum_range_one, negBinomialTrialsPMF_of_lt p (by omega), binomTail_of_lt (by omega)]
  | succ M ih =>
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ, ih, binomTail_succ_trials]
    congr 1
    unfold negBinomialTrialsPMF
    by_cases h : s + 1 ≤ M + 1
    · rw [ite_eq_left h, show M + 1 - 1 = M by omega, show s + 1 - 1 = s by omega,
        show M + 1 - (s + 1) = M - s by omega, pow_succ]
      ring
    · rw [ite_eq_right (by omega : ¬ s + 1 ≤ M + 1), Nat.choose_eq_zero_of_lt (by omega : M < s)]
      simp

-- Fewer than `r` or at least `r` successes in `M` attempts: the weights add up to `1`, for every
-- real `p`.
private theorem sum_range_choose_add_binomTail (r M : ℕ) (p : ℝ) :
    ∑ t ∈ range r, (M.choose t : ℝ) * p ^ t * (1 - p) ^ (M - t) + binomTail M r p = 1 := by
  induction r with
  | zero => rw [sum_range_zero, zero_add, binomTail_zero]
  | succ r ih =>
    rw [sum_range_succ]
    by_cases h : r ≤ M
    · rw [binomTail_eq_mass_add_of_le h] at ih
      linarith
    · rw [binomTail_of_lt (by omega : M < r) p] at ih
      rw [binomTail_of_lt (by omega : M < r + 1), Nat.choose_eq_zero_of_lt (by omega : M < r)]
      simpa using ih

/-- **For $k \ge 2$ successes and a cap of $m \ge 1$ attempts, reporting $(k - 1)/(N - 1)$ when the
$k$-th success comes at an attempt $N \le m$, and otherwise the share $S/m$ of successes among the
$m$ attempts, gives an unbiased estimate of the success probability $p$.** Let $p$ be a real number,
let $P_k(n) = \binom{n-1}{k-1} p^k (1 - p)^{n - k}$ for $n \ge k$ and $P_k(n) = 0$ for $n < k$, and
let $b_m(s) = \binom{m}{s} p^s (1 - p)^{m - s}$. Then

$$\sum_{n = k}^{m} \frac{k - 1}{n - 1}\, P_k(n) + \sum_{s = 0}^{k - 1} \frac{s}{m}\, b_m(s) = p,$$

the first sum being empty when $m < k$.

For $0 \le p \le 1$ and independent attempts, each successful with probability $p$, $P_k(n)$ is the
probability that the $k$-th success comes at attempt $n$ and $b_m(s)$ the probability of $s$
successes in the first $m$ attempts, so the two sums are the two parts of the mean of the reported
number: over the event that the $k$-th success comes within $m$ attempts, and over the event that
fewer than $k$ of the first $m$ attempts succeed.

Source: derived here. Background: J. B. S. Haldane, *On a method of estimating frequencies*,
Biometrika 33 (1945), 222–225 (not read; unverified). -/
theorem capped_rate {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (p : ℝ) :
    ∑ n ∈ range (m + 1), ((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n +
      ∑ s ∈ range k, (s : ℝ) / m * ((m.choose s : ℝ) * p ^ s * (1 - p) ^ (m - s)) = p := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have h1 : ∑ n ∈ range (M + 1 + 1), ((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n =
      p * binomTail M (k - 1) p := by
    rw [sum_congr rfl fun n _ => shift_one hk p n, ← mul_sum, sum_range_succ', Nat.zero_sub,
      negBinomialTrialsPMF_of_lt p (show 0 < k - 1 by omega), add_zero]
    simp only [Nat.add_sub_cancel]
    rw [sum_range_negBinomialTrialsPMF (by omega) p M]
  have h2 : ∑ s ∈ range k, (s : ℝ) / ((M + 1 : ℕ) : ℝ) *
      (((M + 1).choose s : ℝ) * p ^ s * (1 - p) ^ (M + 1 - s)) =
      p * ∑ t ∈ range (k - 1), (M.choose t : ℝ) * p ^ t * (1 - p) ^ (M - t) := by
    rw [show range k = range (k - 1 + 1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)],
      sum_range_succ', mul_sum]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    refine sum_congr rfl fun t _ => ?_
    have hc : ((M : ℝ) + 1) * (M.choose t : ℝ) =
        ((M + 1).choose (t + 1) : ℝ) * ((t : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M t
    have hM : (M : ℝ) + 1 ≠ 0 := by positivity
    have key : ((t : ℝ) + 1) / ((M : ℝ) + 1) * ((M + 1).choose (t + 1) : ℝ) =
        (M.choose t : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hM]
      linarith
    rw [show M + 1 - (t + 1) = M - t by omega]
    push_cast
    calc ((t : ℝ) + 1) / ((M : ℝ) + 1) * (((M + 1).choose (t + 1) : ℝ) * p ^ (t + 1) *
          (1 - p) ^ (M - t))
        = (((t : ℝ) + 1) / ((M : ℝ) + 1) * ((M + 1).choose (t + 1) : ℝ)) * p ^ (t + 1) *
          (1 - p) ^ (M - t) := by ring
      _ = p * ((M.choose t : ℝ) * p ^ t * (1 - p) ^ (M - t)) := by
          rw [key, pow_succ]
          ring
  rw [h1, h2]
  linear_combination p * sum_range_choose_add_binomTail (k - 1) M p

/-- **For $k \ge 1$ successes and $0 < p < 1$, the share $k/N$ of successful attempts is too high on
average, where $N$ is the number of attempts up to the $k$-th success.** Let $N$ be the number of
independent attempts, each successful with probability $p$, up to and including the $k$-th success,
so that $N = n$ with probability $P_k(n) = \binom{n-1}{k-1} p^k (1 - p)^{n - k}$ for $n \ge k$, and
$P_k(n) = 0$ for $n < k$. Then the mean $\sum_{n \ge k} (k/n) P_k(n)$ of $k/N$ is finite and larger
than $p$.

Source: derived here. Background: J. B. S. Haldane, *On a method of estimating frequencies*,
Biometrika 33 (1945), 222–225 (not read; unverified). -/
theorem share_biased_upward {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Summable (fun n : ℕ => (k : ℝ) / n * negBinomialTrialsPMF k p n) ∧
    p < ∑' n : ℕ, (k : ℝ) / n * negBinomialTrialsPMF k p n := by
  have hP0 : ∀ n, 0 ≤ negBinomialTrialsPMF k p n := negBinomialTrialsPMF_nonneg k hp.le hp1.le
  have hPs := hasSum_negBinomialTrialsPMF hk hp hp1.le
  have hfnn : ∀ n : ℕ, 0 ≤ (k : ℝ) / n * negBinomialTrialsPMF k p n :=
    fun n => mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)) (hP0 n)
  have hsum : Summable (fun n : ℕ => (k : ℝ) / n * negBinomialTrialsPMF k p n) := by
    refine Summable.of_nonneg_of_le hfnn (fun n => ?_) hPs.summable
    by_cases hn : k ≤ n
    · have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : (k : ℝ) / n ≤ 1 := (div_le_one hnpos).2 hn'
      calc (k : ℝ) / n * negBinomialTrialsPMF k p n ≤ 1 * negBinomialTrialsPMF k p n :=
            mul_le_mul_of_nonneg_right this (hP0 n)
        _ = negBinomialTrialsPMF k p n := one_mul _
    · rw [negBinomialTrialsPMF_of_lt p (not_le.1 hn), mul_zero]
  refine ⟨hsum, ?_⟩
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · -- one success: the first attempt alone contributes `p`, the second a positive amount
    have hg : HasSum (fun n : ℕ => if n = 1 then p else 0) p := by
      simpa using hasSum_ite_eq 1 p
    refine hasSum_lt (f := fun n : ℕ => if n = 1 then p else 0) (i := 2) (fun n => ?_) ?_ hg
      hsum.hasSum
    · by_cases h1 : n = 1
      · subst h1
        simp [negBinomialTrialsPMF_self]
      · simp only [h1, ↓reduceIte]
        exact hfnn n
    · simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      have := negBinomialTrialsPMF_pos (show 1 ≤ 2 by norm_num) hp hp1
      positivity
  · -- at least two successes: compare with the unbiased estimate, strictly at `k + 1` attempts
    refine hasSum_lt (i := k + 1) (fun n => ?_) ?_ (unbiased_rate hk2 hp hp1.le) hsum.hasSum
    · by_cases hn : k ≤ n
      · have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hnpos : (0 : ℝ) < n := by linarith
        refine mul_le_mul_of_nonneg_right ?_ (hP0 n)
        rw [div_le_div_iff₀ hn1 hnpos]
        nlinarith
      · simp only [negBinomialTrialsPMF_of_lt p (not_le.1 hn), mul_zero, le_refl]
    · have hpos := negBinomialTrialsPMF_pos (show k ≤ k + 1 by omega) hp hp1
      refine mul_lt_mul_of_pos_right ?_ hpos
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      push_cast
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith

/-- **For $k \ge 3$ successes and $0 < p \le 1$, the estimate $(k - 1)/(N - 1)$ has mean squared
error at most $p^2(1 - p)/(k - 2)$, so its relative standard error is at most $1/\sqrt{k - 2}$
whatever $p$, where $N$ is the number of attempts up to the $k$-th success.** Let $N$ be the number
of independent attempts, each successful with probability $p$, up to and including the $k$-th
success, so that $N = n$ with probability $P_k(n) = \binom{n-1}{k-1} p^k (1 - p)^{n - k}$ for
$n \ge k$, and $P_k(n) = 0$ for $n < k$. Let $E$ be the mean squared error
$\sum_{n \ge k} \left(\frac{k - 1}{n - 1} - p\right)^2 P_k(n)$ of the estimate, and $\sqrt{E}/p$ its
relative standard error.

1. $\sum_{n \ge k} \frac{1}{(n - 1)(n - 2)} P_k(n) = \frac{p^2}{(k - 1)(k - 2)}$.
2. The sum defining $E$ converges, and $E \le p^2(1 - p)/(k - 2)$.
3. $\sqrt{E}/p \le 1/\sqrt{k - 2}$.

Source: derived here. Background: J. B. S. Haldane, *On a method of estimating frequencies*,
Biometrika 33 (1945), 222–225 (not read; unverified). -/
theorem relative_precision {k : ℕ} (hk : 3 ≤ k) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * negBinomialTrialsPMF k p n)
      (p ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) ∧
    Summable (fun n : ℕ =>
      (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n) ∧
    ∑' n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n ≤
      p ^ 2 * (1 - p) / ((k : ℝ) - 2) ∧
    √(∑' n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n) / p ≤
      1 / √((k : ℝ) - 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hP0 : ∀ n, 0 ≤ negBinomialTrialsPMF k p n := negBinomialTrialsPMF_nonneg k hp.le hp1
  have hPs := hasSum_negBinomialTrialsPMF (show 1 ≤ k by omega) hp hp1
  have hX := unbiased_rate (show 2 ≤ k by omega) hp hp1
  -- the mean of `(k - 1)(k - 2)/((N - 1)(N - 2))` is `p²`
  have hZ2 : HasSum (fun n : ℕ => ((k : ℝ) - 1) * ((k : ℝ) - 2) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2)) * negBinomialTrialsPMF k p n) (p ^ 2) := by
    have h := (hasSum_negBinomialTrialsPMF (show 1 ≤ k - 2 by omega) hp hp1).mul_left (p ^ 2)
    rw [mul_one] at h
    have h' := hasSum_shift 2 h (by rw [negBinomialTrialsPMF_of_lt p (by omega), mul_zero])
    simpa only [shift_two hk p] using h'
  have hc0 : (0 : ℝ) < ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
  have hZ : HasSum (fun n : ℕ => 1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
      negBinomialTrialsPMF k p n) (p ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
    have h := hZ2.div_const (((k : ℝ) - 1) * ((k : ℝ) - 2))
    refine h.congr_fun fun n => ?_
    symm
    calc ((k : ℝ) - 1) * ((k : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
          negBinomialTrialsPMF k p n / (((k : ℝ) - 1) * ((k : ℝ) - 2))
        = (((k : ℝ) - 1) * ((k : ℝ) - 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) *
          (1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * negBinomialTrialsPMF k p n) := by ring
      _ = 1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * negBinomialTrialsPMF k p n := by
          rw [div_self hc0.ne', one_mul]
  -- the mean of `1/(N - 1)` is `p/(k - 1)`
  have hY : HasSum (fun n : ℕ => 1 / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n)
      (p / ((k : ℝ) - 1)) := by
    have h := hX.div_const ((k : ℝ) - 1)
    refine h.congr_fun fun n => ?_
    have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    symm
    calc ((k : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n / ((k : ℝ) - 1)
        = (((k : ℝ) - 1) / ((k : ℝ) - 1)) * (1 / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n) := by
          ring
      _ = 1 / ((n : ℝ) - 1) * negBinomialTrialsPMF k p n := by rw [div_self h1, one_mul]
  -- the bound on the square of the estimate at every number of attempts from `k` on
  set T : ℝ := ((k : ℝ) - 1) / p with hT
  have hT2 : 2 ≤ T := by
    rw [hT, le_div_iff₀ hp]
    nlinarith
  set B : ℕ → ℝ := fun n => ((k : ℝ) - 1) ^ 2 * ((1 - 1 / T) * (1 / (((n : ℝ) - 1) *
      ((n : ℝ) - 2))) - 1 / (T * (T - 1)) * (1 / ((n : ℝ) - 1)) + 1 / T * (1 / (T * (T - 1)))) -
      2 * p * (((k : ℝ) - 1) / ((n : ℝ) - 1)) + p ^ 2 with hB
  have hpoint : ∀ n : ℕ, k ≤ n →
      (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 ≤ B n := by
    intro n hn
    have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
    set u : ℝ := (n : ℝ) - 1 with hu
    have hu2 : 2 ≤ u := by rw [hu]; linarith
    have hcorr : 0 ≤ (1 / u - 1 / T) * (1 / (u * (u - 1)) - 1 / (T * (T - 1))) := by
      rcases le_total u T with h | h
      · apply mul_nonneg
        · rw [sub_nonneg]
          exact one_div_le_one_div_of_le (by linarith) h
        · rw [sub_nonneg]
          apply one_div_le_one_div_of_le (by nlinarith)
          nlinarith
      · apply mul_nonneg_of_nonpos_of_nonpos
        · rw [sub_nonpos]
          exact one_div_le_one_div_of_le (by linarith) h
        · rw [sub_nonpos]
          apply one_div_le_one_div_of_le (by nlinarith)
          nlinarith
    have hsq : (((k : ℝ) - 1) / u) ^ 2 = ((k : ℝ) - 1) ^ 2 *
        (1 / (u * (u - 1)) - 1 / u * (1 / (u * (u - 1)))) := by
      have hu0 : u ≠ 0 := by linarith
      have hu1 : u - 1 ≠ 0 := by linarith
      field_simp
    have hn2 : (n : ℝ) - 2 = u - 1 := by rw [hu]; ring
    simp only [hB, hn2]
    rw [← hu] at *
    have hk1 : (0 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hcorr hk1, hsq]
  have hBs : HasSum (fun n : ℕ => B n * negBinomialTrialsPMF k p n)
      (((k : ℝ) - 1) ^ 2 * ((1 - 1 / T) * (p ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) -
        1 / (T * (T - 1)) * (p / ((k : ℝ) - 1)) + 1 / T * (1 / (T * (T - 1))) * 1) -
        2 * p * p + p ^ 2 * 1) := by
    have h := (((((hZ.mul_left (1 - 1 / T)).sub (hY.mul_left (1 / (T * (T - 1))))).add
      (hPs.mul_left (1 / T * (1 / (T * (T - 1)))))).mul_left (((k : ℝ) - 1) ^ 2)).sub
      (hX.mul_left (2 * p))).add (hPs.mul_left (p ^ 2))
    refine h.congr_fun fun n => ?_
    simp only [hB]
    ring
  have hval : ((k : ℝ) - 1) ^ 2 * ((1 - 1 / T) * (p ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) -
        1 / (T * (T - 1)) * (p / ((k : ℝ) - 1)) + 1 / T * (1 / (T * (T - 1))) * 1) -
        2 * p * p + p ^ 2 * 1 = p ^ 2 * (1 - p) / ((k : ℝ) - 2) := by
    rw [hT]
    have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
    have h3 : ((k : ℝ) - 1) / p - 1 ≠ 0 := by
      have : ((k : ℝ) - 1) / p - 1 = T - 1 := by rw [hT]
      rw [this]
      linarith
    have hp0 : p ≠ 0 := hp.ne'
    have h4 : (k : ℝ) - 1 - p ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hBs
  have hle : ∀ n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n ≤
      B n * negBinomialTrialsPMF k p n := by
    intro n
    by_cases hn : k ≤ n
    · exact mul_le_mul_of_nonneg_right (hpoint n hn) (hP0 n)
    · simp only [negBinomialTrialsPMF_of_lt p (not_le.1 hn), mul_zero, le_refl]
  have hsum : Summable (fun n : ℕ =>
      (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hP0 n)) (fun n => ?_)
      hPs.summable
    by_cases hn : k ≤ n
    · have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hX0 : 0 ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) := div_nonneg (by linarith) hn1.le
      have hX1 : ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1).2 (by linarith)
      have : (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 ≤ 1 := by nlinarith
      calc (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n
          ≤ 1 * negBinomialTrialsPMF k p n := mul_le_mul_of_nonneg_right this (hP0 n)
        _ = negBinomialTrialsPMF k p n := one_mul _
    · simp only [negBinomialTrialsPMF_of_lt p (not_le.1 hn), mul_zero, le_refl]
  have hV := hasSum_le hle hsum.hasSum hBs
  refine ⟨hZ, hsum, hV, ?_⟩
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hV' : ∑' n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n ≤
      p ^ 2 / ((k : ℝ) - 2) := by
    refine hV.trans ?_
    rw [div_le_div_iff_of_pos_right hk2]
    nlinarith
  rw [div_le_iff₀ hp, one_div_mul_eq_div]
  calc √(∑' n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 * negBinomialTrialsPMF k p n)
      ≤ √(p ^ 2 / ((k : ℝ) - 2)) := Real.sqrt_le_sqrt hV'
    _ = p / √((k : ℝ) - 2) := by rw [Real.sqrt_div' _ hk2.le, Real.sqrt_sq hp.le]

/-- **With a number $n$ of attempts fixed in advance, the variance of the share of successes divided
by $p^2$ is $(1 - p)/(np)$, and for $n \ge 1$ and every real $c$ it exceeds $c$ for some $p$ with
$0 < p < 1$.** Let $S$ have the binomial law of the number of successes in $n$ independent attempts,
each successful with probability $p$, $0 < p \le 1$, and read $S/0$ as $0$ and $a/0$ as $0$.

1. $\operatorname{Var}(S/n)/p^2 = (1 - p)/(np)$.
2. If $n \ge 1$, then for every real $c$ some $q$ with $0 < q < 1$ has $(1 - q)/(nq) > c$.

Source: derived here. -/
theorem fixed_attempts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {n : ℕ}
    {p : I} (hp : 0 < (p : ℝ)) (hX : HasLaw X Bin(ℝ, n, p) P) :
    Var[fun ω => X ω / n; P] / (p : ℝ) ^ 2 = (1 - p) / (n * p) ∧
    (1 ≤ n → ∀ c : ℝ, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < (1 - q) / (n * q)) := by
  refine ⟨?_, fun hn c => ?_⟩
  · have hv := variance_of_hasLaw_binomial hX
    have e : (fun ω => X ω / n) = fun ω => ((n : ℝ))⁻¹ * X ω := by
      funext ω
      ring
    rw [e, variance_const_mul, hv]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨1 / (n * (|c| + 2)), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      nlinarith [abs_nonneg c]
    · have hq : (n : ℝ) * (1 / (n * (|c| + 2))) = 1 / (|c| + 2) := by
        field_simp
      rw [hq, div_div_eq_mul_div, div_one]
      have hc2 : (0 : ℝ) < |c| + 2 := by positivity
      have h1 : (1 : ℝ) / (n * (|c| + 2)) ≤ 1 / (|c| + 2) := by
        rw [div_le_div_iff₀ (by positivity) hc2]
        nlinarith [abs_nonneg c]
      have h2 : (1 / (|c| + 2)) * (|c| + 2) = 1 := by field_simp
      nlinarith [le_abs_self c, abs_nonneg c]

end MathlibExt.Probability.Statistics.SamplingUntilSuccesses
