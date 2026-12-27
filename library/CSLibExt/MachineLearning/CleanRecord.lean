/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson

/-!
# What a clean record of tests proves

A system passed all of its $n$ tests. Each test and each later use fails independently with the
same probability $p$, so that the tests are drawn like the uses. What does the clean record prove
about the next $m$ uses?

* `clean_then_fail_le`: without a prior, the probability that the $n$ tests pass and that at least
  one of the next $m$ uses fails is at most $\frac{m}{n + m}\left(\frac{n}{n + m}\right)^{n/m}$,
  whatever $p$, and at most $m/(e n)$; for $m = n$ this is $1/4$. It is the probability of the joint
  event, not that of a failure given the clean record, which needs a prior.
* `clean_record_test`: as a test at the level $\delta$, the clean record rejects exactly the failure
  probabilities $p \ge 1 - \delta^{1/n}$, and $1 - \delta^{1/n} \le \log(1/\delta)/n$. This number
  is the upper Clopper–Pearson endpoint for no failure at the level $2\delta$.
* `clean_tests_one_percent`: for $p = 1/100$ and $\delta = 1/20$, $299$ tests are enough and $298$
  are not.
* `uniform_prior_next_uses`: with a uniform prior on $p$, after $n$ clean tests the next $m$ uses
  are all right with probability $(n + 1)/(n + m + 1)$: $(n + 1)/(n + 2)$ for the next use, and
  $1/2$ for the next $n + 1$ uses.

**Reading.** A clean record of $n$ tests speaks about a number of uses of the order of $n$. Without
a prior, a clean record followed by a failure within the next $n$ uses keeps a probability up to
$1/4$; with a uniform prior the next $n + 1$ uses are all right with probability $1/2$ only. At the
level $1/20$ the rejected failure probabilities start below $\log 20/n$, about $3/n$ (not
formalized). Nothing is claimed on tests chosen by somebody who looks for failures, on uses that
differ from the tests, or on dependent failures.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.1.1 (not read;
  unverified).
* J. A. Hanley and A. Lippman-Hand, *If Nothing Goes Wrong, Is Everything All Right?*, JAMA 249,
  1983 (not read; unverified).
* K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 4 (the
  beta-binomial model) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.CleanRecord

open Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open MathlibExt.Probability.Statistics.ExactTests (clopperPearsonUpper)

open Finset

/-! ### Tests and uses that fail independently -/

-- The weights of `k` independent uses sum to `1`.
private theorem sum_uses (p : ℝ) (k : ℕ) :
    ∑ x : Fin k → Bool, ∏ i, (if x i then p else 1 - p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then p else 1 - p)]
  simp

-- All `k` uses pass with probability `(1 - p) ^ k`.
private theorem sum_all_pass (p : ℝ) (k : ℕ) :
    ∑ x : Fin k → Bool, (∏ i, if x i then p else 1 - p) * (if ∀ i, x i = false then 1 else 0) =
      (1 - p) ^ k := by
  have e : ∀ x : Fin k → Bool, (∏ i, if x i then p else 1 - p) *
      (if ∀ i, x i = false then 1 else 0) =
      ∏ i, (if x i = false then (if x i then p else 1 - p) else 0) := by
    intro x
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun x _ => e x, ← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
    if b = false then (if b then p else 1 - p) else 0)]
  simp

/-! ### The largest probability of a clean record followed by a failure -/

-- Weighted AM-GM: `X ^ r (1 - X) ≤ a ^ r b` for `X ∈ [0, 1]`, with `a = n/(n+m)`, `b = m/(n+m)`,
-- `r = n/m`.
private theorem rpow_mul_one_sub_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : ℝ} (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) :
    X ^ ((n : ℝ) / m) * (1 - X) ≤ ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m) * (m / (n + m)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℝ := n / (n + m) with ha
  set b : ℝ := m / (n + m) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a + b = 1 := by
    rw [ha, hb, ← add_div, div_self (by positivity)]
  have hr : a / b = (n : ℝ) / m := by
    rw [ha, hb]
    field_simp
  have h := geom_mean_le_arith_mean2_weighted ha0.le hb0.le (div_nonneg hX0 ha0.le)
    (div_nonneg (sub_nonneg.2 hX1) hb0.le) hab
  have h1 : a * (X / a) + b * ((1 - X) / b) = 1 := by
    field_simp
    ring
  rw [h1] at h
  have h2 := rpow_le_rpow (mul_nonneg (rpow_nonneg (div_nonneg hX0 ha0.le) _)
    (rpow_nonneg (div_nonneg (sub_nonneg.2 hX1) hb0.le) _)) h (one_div_nonneg.2 hb0.le)
  rw [one_rpow, mul_rpow (rpow_nonneg (div_nonneg hX0 ha0.le) _)
    (rpow_nonneg (div_nonneg (sub_nonneg.2 hX1) hb0.le) _), ← rpow_mul (div_nonneg hX0 ha0.le),
    ← rpow_mul (div_nonneg (sub_nonneg.2 hX1) hb0.le), mul_one_div, mul_one_div, div_self hb0.ne',
    rpow_one, hr, div_rpow hX0 ha0.le] at h2
  have hpos : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (rpow_pos_of_pos ha0 _) hb0
  have h3 : X ^ ((n : ℝ) / m) / a ^ ((n : ℝ) / m) * ((1 - X) / b) =
      X ^ ((n : ℝ) / m) * (1 - X) / (a ^ ((n : ℝ) / m) * b) := by
    field_simp
  rw [h3, div_le_one hpos] at h2
  exact h2

/-- **The probability that $n$ independent tests pass and that at least one of the next $m$ uses
fails is at most $\frac{m}{n + m}\left(\frac{n}{n + m}\right)^{n/m}$, whatever the failure
probability $p \in [0, 1]$; the bound is attained for $m \ge 1$, and it is at most $m/(e n)$ for
$n \ge 1$.**

Let $n$ and $m$ be natural numbers, and let $n$ tests and then $m$ uses each fail with probability
$p$, independently. An outcome is a pattern $x$ of failures of the tests and a pattern $y$ of
failures of the uses, with the weight $\prod_i w(x_i) \prod_j w(y_j)$, where $w$ is $p$ for a
failure and $1 - p$ otherwise. Real powers follow the conventions $0^0 = 1$ and $0/0 = 0$.

1. For every real $p$, the total weight of the outcomes in which every test passes and some use
   fails is $(1 - p)^n (1 - (1 - p)^m)$.
2. For $0 \le p \le 1$,
   $(1 - p)^n (1 - (1 - p)^m) \le \frac{m}{n + m}\left(\frac{n}{n + m}\right)^{n/m}$.
3. If $m \ge 1$, equality holds at some $p \in [0, 1]$ with $(1 - p)^m = n/(n + m)$.
4. If $n \ge 1$, then $\frac{m}{n + m}\left(\frac{n}{n + m}\right)^{n/m} \le m/(e n)$.

This is the probability of the joint event, not the probability of a failure given the clean tests.

Source: derived here. Background: J. A. Hanley and A. Lippman-Hand, *If Nothing Goes Wrong, Is
Everything All Right?*, JAMA 249, 1983 (not read; unverified). -/
theorem clean_then_fail_le {n m : ℕ} :
    (∀ p : ℝ, ∑ x : (Fin n → Bool) × (Fin m → Bool),
        ((∏ i, if x.1 i then p else 1 - p) * ∏ j, if x.2 j then p else 1 - p) *
          (if (∀ i, x.1 i = false) ∧ ∃ j, x.2 j = true then 1 else 0) =
        (1 - p) ^ n * (1 - (1 - p) ^ m)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (1 - p) ^ n * (1 - (1 - p) ^ m) ≤ m / (n + m) * ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m)) ∧
    (1 ≤ m → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1 - p) ^ m = n / (n + m) ∧
      (1 - p) ^ n * (1 - (1 - p) ^ m) = m / (n + m) * ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m)) ∧
    (1 ≤ n → m / (n + m) * ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m) ≤ m / (exp 1 * n)) := by
  refine ⟨fun p => ?_, fun p hp0 hp1 => ?_, fun hm => ?_, fun hn => ?_⟩
  · -- the probability of a clean record followed by a failure
    rw [Fintype.sum_prod_type]
    have e : ∀ (x : Fin n → Bool) (y : Fin m → Bool),
        ((∏ i, if x i then p else 1 - p) * ∏ j, if y j then p else 1 - p) *
          (if (∀ i, x i = false) ∧ ∃ j, y j = true then 1 else 0) =
        ((∏ i, if x i then p else 1 - p) * (if ∀ i, x i = false then 1 else 0)) *
          ((∏ j, if y j then p else 1 - p) -
            (∏ j, if y j then p else 1 - p) * (if ∀ j, y j = false then 1 else 0)) := by
      intro x y
      by_cases hx : ∀ i, x i = false <;> by_cases hy : ∀ j, y j = false
      · simp [hx, hy]
      · have : ∃ j, y j = true := by
          push Not at hy
          obtain ⟨j, hj⟩ := hy
          exact ⟨j, by simpa using hj⟩
        simp [hx, hy, this]
      · simp [hx]
      · simp [hx]
    simp only [e, ← mul_sum, sum_sub_distrib, sum_uses, sum_all_pass, ← sum_mul]
  · -- weighted AM-GM applied to `(1 - p) ^ m`
    have hu0 : 0 ≤ 1 - p := by linarith
    have hu1 : 1 - p ≤ 1 := by linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_add, zero_div, rpow_zero, mul_one,
        div_self hm0.ne']
      linarith [pow_nonneg hu0 m]
    have h := rpow_mul_one_sub_le hn hm (pow_nonneg hu0 m) (pow_le_one₀ hu0 hu1)
    have hpow : ((1 - p) ^ m) ^ ((n : ℝ) / m) = (1 - p) ^ n := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [← rpow_natCast, ← rpow_mul hu0, mul_div_cancel₀ _ hm0, rpow_natCast]
    rw [hpow] at h
    linarith
  · -- the failure probability where the bound is attained
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set a : ℝ := n / (n + m) with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine ⟨1 - a ^ ((1 : ℝ) / m), ?_, ?_, ?_, ?_⟩
    · linarith [rpow_le_one ha0 ha1 (one_div_nonneg.2 hm0.le)]
    · linarith [rpow_nonneg ha0 ((1 : ℝ) / m)]
    · rw [sub_sub_cancel, ← rpow_natCast, ← rpow_mul ha0, one_div_mul_cancel hm0.ne', rpow_one]
    · have h1 : (a ^ ((1 : ℝ) / m)) ^ m = a := by
        rw [← rpow_natCast, ← rpow_mul ha0, one_div_mul_cancel hm0.ne', rpow_one]
      have h2 : (a ^ ((1 : ℝ) / m)) ^ n = a ^ ((n : ℝ) / m) := by
        rw [← rpow_natCast, ← rpow_mul ha0, one_div_mul_eq_div]
      rw [sub_sub_cancel, h1, h2]
      have : 1 - a = m / (n + m) := by
        rw [ha]
        field_simp
        ring
      rw [this]
      ring
  · -- at most `m/(e n)`, from `log(1 + t) ≥ t/(1 + t)`
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog := one_sub_inv_le_log_of_pos (x := ((n : ℝ) + m) / n) (by positivity)
    rw [inv_div] at hlog
    have hkey : (n : ℝ) / m * log ((n : ℝ) / (n + m)) ≤ log (((n : ℝ) + m) / n) - 1 := by
      have e1 : log ((n : ℝ) / (n + m)) = -log (((n : ℝ) + m) / n) := by
        rw [← log_inv, inv_div]
      rw [e1]
      have e2 : 1 - (n : ℝ) / (n + m) = m / (n + m) := by
        field_simp
        ring
      rw [e2] at hlog
      have : (1 : ℝ) ≤ log (((n : ℝ) + m) / n) * ((n + m) / m) := by
        calc (1 : ℝ) = m / (n + m) * ((n + m) / m) := by field_simp
          _ ≤ log (((n : ℝ) + m) / n) * ((n + m) / m) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
      have e3 : log (((n : ℝ) + m) / n) * ((n + m) / m) =
          log (((n : ℝ) + m) / n) + n / m * log (((n : ℝ) + m) / n) := by
        field_simp
        ring
      rw [e3] at this
      linarith
    have hexp : ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m) ≤ ((n : ℝ) + m) / n / exp 1 := by
      rw [rpow_def_of_pos (by positivity), mul_comm, ← exp_log (by positivity : (0 : ℝ) <
        ((n : ℝ) + m) / n), ← exp_sub]
      exact exp_le_exp.2 hkey
    calc (m : ℝ) / (n + m) * ((n : ℝ) / (n + m)) ^ ((n : ℝ) / m)
        ≤ m / (n + m) * (((n : ℝ) + m) / n / exp 1) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = m / (exp 1 * n) := by
          field_simp

-- Without failures, `n` tests pass with probability `1 - P(at least one failure)`.
private theorem one_sub_binomTail_one (n : ℕ) (p : ℝ) :
    1 - ProbabilityTheory.binomTail n 1 p = (1 - p) ^ n := by
  have h := ProbabilityTheory.binomTail_eq_mass_add_of_le (Nat.zero_le n) p
  rw [ProbabilityTheory.binomTail_zero] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
    Nat.sub_zero] at h
  linarith

-- The `n`-th root of `δ` raised to the power `n`.
private theorem rpow_inv_pow {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    (δ ^ ((1 : ℝ) / n)) ^ n = δ := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  rw [← rpow_natCast, ← rpow_mul hδ, one_div_mul_cancel hn0, rpow_one]

/-- **After $n \ge 1$ clean tests, the failure probabilities $p \ge 1 - \delta^{1/n}$ are rejected
at the level $\delta$, and no smaller one; $1 - \delta^{1/n} \le \log(1/\delta)/n$, and for
$\delta \le 1$ this number is the upper Clopper–Pearson endpoint for no failure at the level
$2\delta$.**

Let $n \ge 1$ and $\delta \ge 0$. If each test fails with probability $p \in [0, 1]$, independently,
all $n$ tests pass with probability $(1 - p)^n$; the failure probability $p$ is rejected at the
level $\delta$ after $n$ clean tests when $(1 - p)^n \le \delta$.

1. For every $p \in [0, 1]$, $(1 - p)^n \le \delta$ if and only if $1 - \delta^{1/n} \le p$.
2. If $\delta > 0$, then $1 - \delta^{1/n} \le \log(1/\delta)/n$.
3. If $\delta \le 1$, then $1 - \delta^{1/n}$ is the upper endpoint of the two-sided Clopper–Pearson
   interval at the level $2\delta$ after no failure in $n$ trials, the supremum of the
   $p \in [0, 1]$ such that the probability $(1 - p)^n$ of no failure is at least
   $2\delta/2 = \delta$. The factor $2$ comes from the two sides of the interval, each of which gets
   the error $\delta$.

Source: derived here. Background: J. A. Hanley and A. Lippman-Hand, *If Nothing Goes Wrong, Is
Everything All Right?*, JAMA 249, 1983 (not read; unverified). -/
theorem clean_record_test {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ((1 - p) ^ n ≤ δ ↔ 1 - δ ^ ((1 : ℝ) / n) ≤ p)) ∧
    (0 < δ → 1 - δ ^ ((1 : ℝ) / n) ≤ log (1 / δ) / n) ∧
    (δ ≤ 1 → clopperPearsonUpper n 0 (2 * δ) = 1 - δ ^ ((1 : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun p hp0 hp1 => ?_, fun hδ0 => ?_, fun hδ1 => ?_⟩
  · -- `(1 - p) ^ n ≤ δ` exactly when `1 - p ≤ δ ^ (1/n)`
    have hu0 : 0 ≤ 1 - p := by linarith
    have h := pow_le_pow_iff_left₀ hu0 (rpow_nonneg hδ ((1 : ℝ) / n)) (by omega : n ≠ 0)
    rw [rpow_inv_pow hδ hn] at h
    rw [h]
    constructor <;> intro h' <;> linarith
  · -- `δ ^ (1/n) = e ^ (log δ / n) ≥ 1 + log δ / n`
    have h1 : δ ^ ((1 : ℝ) / n) = exp (log δ / n) := by
      rw [rpow_def_of_pos hδ0, mul_one_div]
    have h2 := add_one_le_exp (log δ / n)
    have h3 : log (1 / δ) = -log δ := by rw [one_div, log_inv]
    rw [h1, h3, neg_div]
    linarith
  · -- the upper Clopper–Pearson endpoint after no failure
    have hr0 := rpow_nonneg hδ ((1 : ℝ) / n)
    have hr1 := rpow_le_one hδ hδ1 (one_div_nonneg.2 hn0.le)
    refine MathlibExt.Probability.Statistics.ExactTests.clopperPearsonUpper_eq_of_binomTail_eq
      (by omega) ⟨by linarith, by linarith⟩ ?_
    rw [zero_add, one_sub_binomTail_one, sub_sub_cancel, rpow_inv_pow hδ hn]
    ring

/-- **$299$ clean tests are enough to reject the failure probability $1/100$ at the level $1/20$,
and $298$ are not.** For every natural number $k$, $(1 - 1/100)^k \le 1/20$ if and only if
$k \ge 299$.

Source: derived here. Background: J. A. Hanley and A. Lippman-Hand, *If Nothing Goes Wrong, Is
Everything All Right?*, JAMA 249, 1983 (not read; unverified). -/
theorem clean_tests_one_percent (k : ℕ) : (1 - 1 / 100 : ℝ) ^ k ≤ 1 / 20 ↔ 299 ≤ k := by
  have e : (1 - 1 / 100 : ℝ) = 99 / 100 := by norm_num
  rw [e]
  have h299 : (99 / 100 : ℝ) ^ 299 ≤ 1 / 20 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num), one_mul,
      show 299 = 13 * 23 by norm_num, pow_mul, pow_mul]
    have h : (99 ^ 13) ^ 23 * 20 ≤ (100 ^ 13) ^ 23 := by decide
    exact_mod_cast h
  have h298 : (1 / 20 : ℝ) < (99 / 100) ^ 298 := by
    rw [div_pow, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul,
      show 298 = 2 * 149 by norm_num, pow_mul, pow_mul]
    have h : (100 ^ 2) ^ 149 < (99 ^ 2) ^ 149 * 20 := by decide
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have h1 : (99 / 100 : ℝ) ≤ 1 := by norm_num
  constructor
  · intro h
    by_contra hk
    have := pow_le_pow_of_le_one h0 h1 (by omega : k ≤ 298)
    exact lt_irrefl _ (h298.trans_le (this.trans h))
  · intro hk
    exact (pow_le_pow_of_le_one h0 h1 hk).trans h299

/-- **With a uniform prior on the probability that a use is right, $n$ clean tests have probability
$1/(n + 1)$, and after them the next $m$ uses are all right with probability $(n + 1)/(n + m + 1)$:
$(n + 1)/(n + 2)$ for the next use, and $1/2$ for the next $n + 1$ uses.**

Let the probability $\theta$ that a use is right be uniform on $[0, 1]$, the law
$\mathrm{Beta}(1, 1)$, and given $\theta$ let the uses be right independently with probability
$\theta$. The probabilities below are averaged over this prior; after the tests, over the law of
$\theta$ given that the $n$ tests were right (the posterior law).

1. The probability that $n$ uses are all right is $1/(n + 1)$.
2. Given that $n$ tests were all right, the next $m$ uses are all right with probability
   $(n + 1)/(n + m + 1)$.
3. $\int_0^1 \theta^{n + m}\,d\theta \big/ \int_0^1 \theta^n\,d\theta = (n + 1)/(n + m + 1)$.

Source: derived here, except that items 1 and 2 are values of the beta-binomial model: K. P.
Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 4 (the
beta-binomial model) (not read; unverified), and C. M. Bishop, *Pattern Recognition and Machine
Learning*, Springer, 2006, §2.1.1 (not read; unverified). Background: J. A. Hanley and A.
Lippman-Hand, *If Nothing Goes Wrong, Is Everything All Right?*, JAMA 249, 1983 (not read;
unverified). -/
theorem uniform_prior_next_uses (n m : ℕ) :
    (binomialKernel n ∘ₘ betaMeasure 1 1) {n} = ENNReal.ofReal (1 / (n + 1)) ∧
    haveI := isProbabilityMeasureBeta (zero_lt_one' ℝ) (zero_lt_one' ℝ)
    (binomialKernel m ∘ₘ ((binomialKernel n)†(betaMeasure 1 1)) n) {m} =
      ENNReal.ofReal ((n + 1) / (n + m + 1)) ∧
    (∫ θ in (0 : ℝ)..1, θ ^ (n + m)) / (∫ θ in (0 : ℝ)..1, θ ^ n) = (n + 1) / (n + m + 1) := by
  have hbeta : ∀ x : ℝ, 0 < x → beta x 1 = 1 / x := by
    intro x hx
    rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hx.ne']
    field_simp [(Real.Gamma_pos_of_pos hx).ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [binomialKernel_comp_betaMeasure one_pos one_pos, Nat.choose_self, Nat.sub_self,
      Nat.cast_zero, add_zero, hbeta _ (by positivity), hbeta _ one_pos]
    congr 1
    push_cast
    ring
  · have := isProbabilityMeasureBeta (zero_lt_one' ℝ) (zero_lt_one' ℝ)
    rw [posterior_binomialKernel_betaMeasure one_pos one_pos le_rfl, Nat.sub_self,
      Nat.cast_zero, add_zero, binomialKernel_comp_betaMeasure (by positivity) one_pos,
      Nat.choose_self, Nat.sub_self, Nat.cast_zero, add_zero, hbeta _ (by positivity),
      hbeta _ (by positivity)]
    congr 1
    field_simp
    ring
  · rw [integral_pow, integral_pow]
    push_cast
    field_simp
    ring

end Cslib.MachineLearning.CleanRecord
