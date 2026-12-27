/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BinomialFactorialMoments

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The pass@k estimator

A model that solves a task with probability $p$ on each attempt solves it at least once in $k$
independent attempts with probability $\mathrm{pass@}k = 1 - (1 - p)^k$. To estimate this from
$n \ge k$ attempts, $c$ of them successful, Chen et al. (not read; unverified) use

$$1 - \binom{n - c}{k} \Big/ \binom{n}{k},$$

the fraction of the $k$-element subsets of the $n$ attempts that contain a success, since
$\binom{n - c}{k}$ of them contain only failures. Its expectation is exactly $1 - (1 - p)^k$,
whereas the plug-in value $1 - (1 - c/n)^k$, which replaces $p$ by the observed rate $c/n$, has
expectation at most $1 - (1 - p)^k$, with equality only when $k \le 1$ or $p \in \{0, 1\}$.

## Main definitions and statements

* The pass@k of a success probability, and its expression as the probability that a binomial
  count with $k$ trials is positive.
* The estimator $1 - \binom{n - c}{k} / \binom{n}{k}$, its two product forms, and its
  unbiasedness when $c$ has the binomial law $\operatorname{Bin}(n, p)$.
* The plug-in value $1 - (1 - c/n)^k$ and its downward bias, with the equality cases and the
  strict inequality in the other cases.

## Conventions

A division by $0$ is $0$, and $\binom{m}{k} = 0$ for $k > m$.

## References

* [M. Chen et al., *Evaluating large language models trained on code*][chen2021evaluating]
  (not read; unverified)
* [S. Kulal, P. Pasupat, K. Chandra, M. Lee, O. Padon, A. Aiken and P. Liang, *SPoC: search-based
  pseudocode to code*][kulal2019spoc] (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

namespace Cslib.MachineLearning.VerifiableRewards

/-! ### pass@k -/

/-- **pass@k.** For a real number $p$ and an integer $k \ge 0$, the pass@k of $p$ is

$$\mathrm{pass@}k(p) = 1 - (1 - p)^k.$$

For $p \in [0, 1]$ it is the probability that at least one of $k$ independent attempts, each
successful with probability $p$, succeeds.

Source: [S. Kulal, P. Pasupat, K. Chandra, M. Lee, O. Padon, A. Aiken and P. Liang, *SPoC:
search-based pseudocode to code* (not read; unverified)][kulal2019spoc], for the measure of success
within $k$ attempts, and [M. Chen et al., *Evaluating large language models trained on code*
(Section 2.1) (not read; unverified)][chen2021evaluating], which calls this measure pass@k; the
formula for a fixed success probability, and its reading as a probability, are derived here. -/
noncomputable def passAtK (k : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ k

/-- **pass@k is the probability of at least one success.** Let $k \ge 0$ be an integer and
$p \in [0, 1]$, and let $X$ have the binomial law $\operatorname{Bin}(k, p)$, the number of
successes among $k$ independent attempts that each succeed with probability $p$. Then

$$\Pr(X \ge 1) = 1 - (1 - p)^k.$$

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which defines pass@k as the probability that at least
one of $k$ samples is correct; the binomial form is derived here. -/
theorem passAtK_eq_measureReal_binomial (k : ℕ) (p : I) :
    passAtK k p = Bin(k, p).real {c | 1 ≤ c} := by
  have h : {c : ℕ | 1 ≤ c} = {0}ᶜ := by
    ext c
    simp [Nat.one_le_iff_ne_zero]
  rw [h, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero, passAtK]

/-! ### The estimator -/

/-- **The pass@k estimator.** For integers $n, k, c \ge 0$, the pass@k estimator from $n$
attempts of which $c$ succeed is

$$\widehat{\mathrm{pass@}k}(n, c) = 1 - \binom{n - c}{k} \Big/ \binom{n}{k},$$

with $\binom{m}{k} = 0$ for $k > m$, $n - c = 0$ for $c > n$, and a division by $0$ equal to $0$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1,
Equation (1)) (not read; unverified)][chen2021evaluating], for $1 \le k \le n$. -/
noncomputable def passAtKEstimator (n k c : ℕ) : ℝ :=
  1 - ((n - c).choose k : ℝ) / n.choose k

-- The estimator lies in `[0, 1]`.
theorem passAtKEstimator_nonneg (n k c : ℕ) : 0 ≤ passAtKEstimator n k c := by
  rw [passAtKEstimator, sub_nonneg]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n c))
    (Nat.cast_nonneg _)

theorem passAtKEstimator_le_one (n k c : ℕ) : passAtKEstimator n k c ≤ 1 := by
  rw [passAtKEstimator, sub_le_self_iff]
  positivity

-- With fewer than `k` failures, every choice of `k` attempts includes a success.
theorem passAtKEstimator_eq_one_of_lt {n k c : ℕ} (h : n - c < k) :
    passAtKEstimator n k c = 1 := by
  rw [passAtKEstimator, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div, sub_zero]

-- With no success, the estimate is `0` when `k ≤ n`.
theorem passAtKEstimator_zero {n k : ℕ} (hk : k ≤ n) : passAtKEstimator n k 0 = 0 := by
  rw [passAtKEstimator, Nat.sub_zero, div_self (by exact_mod_cast (Nat.choose_pos hk).ne'),
    sub_self]

/-- **The pass@k estimator as a product over $k$ factors.** Let $n, k \ge 0$ and $0 \le c \le n$
be integers. Then

$$1 - \binom{n - c}{k} \Big/ \binom{n}{k} = 1 - \prod_{i=0}^{k-1} \frac{n - c - i}{n - i},$$

with $\binom{m}{k} = 0$ for $k > m$ and a division by $0$ equal to $0$. The product is $0$ when
$n - c < k$, its factor $i = n - c$ being $0$; when $k > n$, both sides are $1$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], for $1 \le k \le n$; this product form, and the cases
$k = 0$ and $k > n$, are derived here. -/
theorem passAtKEstimator_eq_one_sub_prod {n k c : ℕ} (hc : c ≤ n) :
    passAtKEstimator n k c = 1 - ∏ i ∈ range k, ((n : ℝ) - c - i) / (n - i) := by
  rcases lt_or_ge n k with hk | hk
  · rw [passAtKEstimator_eq_one_of_lt (by omega),
      prod_eq_zero (i := n) (mem_range.mpr hk) (by simp), sub_zero]
  rw [passAtKEstimator, prod_div_distrib]
  congr 1
  have hden : ∏ i ∈ range k, ((n : ℝ) - i) = n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
  have hnum : ∏ i ∈ range k, ((n : ℝ) - c - i) = (n - c).descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    rcases le_or_gt k (n - c) with hkc | hkc
    · refine prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (by have := mem_range.mp hi; omega), Nat.cast_sub hc]
    · rw [prod_eq_zero (i := n - c) (mem_range.mpr hkc) (by rw [Nat.cast_sub hc]; ring),
        prod_eq_zero (i := n - c) (mem_range.mpr hkc) (by simp)]
  rw [hnum, hden, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos k).ne')]

-- One more success removes the factor `(n - c - k) / (n - c)` from the ratio of binomial
-- coefficients: `C(n - c - 1, k) (n - c) = C(n - c, k) (n - c - k)` in the reals.
private theorem choose_mul_eq {m k : ℕ} :
    ((m.choose k : ℕ) : ℝ) * (m + 1) = ((m + 1).choose k : ℕ) * ((m : ℝ) + 1 - k) := by
  rcases le_or_gt k (m + 1) with hk | hk
  · have h := Nat.choose_mul_succ_eq m k
    have h' : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - k := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    rw [← h']
    exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.choose_eq_zero_of_lt hk]
    simp

/-- **The pass@k estimator as a product over the $c$ successes.** Let $n, k, c$ be integers with
$k \le n$ and $0 \le c \le n$. Then

$$1 - \binom{n - c}{k} \Big/ \binom{n}{k} = 1 - \prod_{i = n - c + 1}^{n} \Bigl(1 - \frac{k}{i}
\Bigr),$$

where the product is $0$ when $n - c < k$, its factor $i = k$ being $0$, and is $1$ when $c = 0$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1 and
Figure 3) (not read; unverified)][chen2021evaluating], which computes the estimator in this
form, for $1 \le k \le n$; the case $k = 0$ is included here. -/
theorem passAtKEstimator_eq_one_sub_prod_Ioc {n k c : ℕ} (hk : k ≤ n) (hc : c ≤ n) :
    passAtKEstimator n k c = 1 - ∏ i ∈ Ioc (n - c) n, (1 - (k : ℝ) / i) := by
  rw [passAtKEstimator]
  congr 1
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  induction c with
  | zero => simp [div_self hpos.ne']
  | succ c ih =>
    have hc' : c < n := hc
    obtain ⟨m, hm⟩ : ∃ m, n - c = m + 1 := ⟨n - (c + 1), by omega⟩
    have hm' : n - (c + 1) = m := by omega
    have hmn : m < n := by omega
    have hstep : ((m.choose k : ℕ) : ℝ) / n.choose k =
        (1 - (k : ℝ) / (m + 1)) * (((m + 1).choose k : ℕ) / n.choose k) := by
      have h := choose_mul_eq (m := m) (k := k)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      linear_combination h
    rw [hm', hstep, ← hm, ih hc'.le, hm, ← insert_Ioc_add_one_left_eq_Ioc hmn,
      prod_insert (by simp)]
    push_cast
    ring

/-- **The pass@k estimator is unbiased.** Let $n, k$ be integers with $0 \le k \le n$, let
$p \in [0, 1]$, and let $c$ have the binomial law $\operatorname{Bin}(n, p)$, the number of
successes among $n$ independent attempts that each succeed with probability $p$. Then

$$\mathbb{E}\Bigl[1 - \binom{n - c}{k} \Big/ \binom{n}{k}\Bigr] = 1 - (1 - p)^k.$$

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which states that the estimator is unbiased, for
$1 \le k \le n$; the case $k = 0$, where both sides are $0$, is included here. -/
theorem integral_passAtKEstimator {n k : ℕ} (hk : k ≤ n) (p : I) :
    ∫ c, passAtKEstimator n k c ∂Bin(n, p) = passAtK k p := by
  have hpos : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp only [passAtKEstimator]
  rw [integral_sub (integrable_binomial _) (integrable_binomial _), integral_const,
    integral_div, integral_choose_sub_binomial, mul_div_cancel_left₀ _ hpos]
  simp [passAtK]

-- The same statement for a random variable `C` with law `Bin(n, p)`.
theorem integral_passAtKEstimator_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {C : Ω → ℕ} {n k : ℕ} {p : I} (hC : HasLaw C Bin(n, p) P) (hk : k ≤ n) :
    ∫ ω, passAtKEstimator n k (C ω) ∂P = passAtK k p := by
  rw [← integral_passAtKEstimator hk p, ← hC.integral_comp .of_discrete]
  rfl

/-! ### The plug-in value -/

/-- **The plug-in estimate of pass@k.** For integers $n, k, c \ge 0$, the plug-in estimate of
pass@k from $n$ attempts of which $c$ succeed replaces the success probability by the observed
rate $c/n$:

$$1 - \Bigl(1 - \frac{c}{n}\Bigr)^k,$$

with $c/0 = 0$, so that the estimate is $0$ when $n = 0$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which notes that this estimate is biased. -/
noncomputable def plugInPassAtK (n k c : ℕ) : ℝ :=
  1 - (1 - (c : ℝ) / n) ^ k

-- The binomial weights `C(n, c) p ^ c (1 - p) ^ (n - c)` sum to `1` and have mean `n p`.
private theorem sum_binomial_weights (n : ℕ) (p : I) :
    ∑ c ∈ Iic n, (n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c) = 1 := by
  have h := integral_binomial (n := n) (p := p) (fun _ : ℕ => (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

private theorem sum_binomial_weights_mul (n : ℕ) (p : I) :
    ∑ c ∈ Iic n, (n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c) * c = n * p := by
  have h := integral_choose_binomial (n := n) (p := p) 1
  rw [integral_binomial] at h
  simpa [Nat.choose_one_right, smul_eq_mul] using h

-- The expectation of the plug-in estimate as a weighted sum of `(1 - c / n) ^ k`.
private theorem integral_plugInPassAtK (n k : ℕ) (p : I) :
    ∫ c, plugInPassAtK n k c ∂Bin(n, p) =
      1 - ∑ c ∈ Iic n, ((n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c)) •
        (1 - (c : ℝ) / n) ^ k := by
  simp only [plugInPassAtK]
  rw [integral_sub (integrable_binomial _) (integrable_binomial _), integral_const,
    integral_binomial]
  simp

-- The weighted mean of `1 - c / n` is `1 - p`, for `n ≥ 1`.
private theorem sum_binomial_weights_smul_one_sub {n : ℕ} (hn : 1 ≤ n) (p : I) :
    ∑ c ∈ Iic n, ((n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c)) • (1 - (c : ℝ) / n) =
      1 - p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : ∀ c ∈ Iic n, ((n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c)) • (1 - (c : ℝ) / n) =
      (n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c) -
        (n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c) * c / n := fun c _ => by
    rw [smul_eq_mul]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_div, sum_binomial_weights, sum_binomial_weights_mul,
    mul_div_cancel_left₀ _ hn']

private theorem one_sub_div_mem {n c : ℕ} (hc : c ∈ Iic n) :
    1 - (c : ℝ) / n ∈ Set.Ici (0 : ℝ) := by
  rw [Set.mem_Ici, sub_nonneg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_le_one_of_le₀ (by exact_mod_cast mem_Iic.mp hc) (Nat.cast_nonneg _)

/-- **The plug-in estimate of pass@k is biased low.** Let $n, k \ge 0$ be integers, let
$p \in [0, 1]$, and let $c$ have the binomial law $\operatorname{Bin}(n, p)$, the number of
successes among $n$ independent attempts that each succeed with probability $p$. Then

$$\mathbb{E}\Bigl[1 - \Bigl(1 - \frac{c}{n}\Bigr)^k\Bigr] \le 1 - (1 - p)^k,$$

with $c/0 = 0$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which notes that the plug-in estimate is biased; the
direction of the bias and this statement are derived here. -/
theorem integral_plugInPassAtK_le (n k : ℕ) (p : I) :
    ∫ c, plugInPassAtK n k c ∂Bin(n, p) ≤ passAtK k p := by
  rw [integral_plugInPassAtK, passAtK, sub_le_sub_iff_left]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, sub_zero, one_pow, smul_eq_mul, mul_one]
    rw [sum_binomial_weights]
    exact pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)
  · have h := (convexOn_pow k).map_sum_le (fun c _ => binomial_nonneg)
      (sum_binomial_weights n p) fun c hc => one_sub_div_mem (n := n) hc
    rwa [sum_binomial_weights_smul_one_sub hn p] at h

/-- **When the plug-in estimate of pass@k is unbiased.** Let $n \ge 1$ and $k \ge 0$ be integers,
let $p \in [0, 1]$, and let $c$ have the binomial law $\operatorname{Bin}(n, p)$. Then

$$\mathbb{E}\Bigl[1 - \Bigl(1 - \frac{c}{n}\Bigr)^k\Bigr] = 1 - (1 - p)^k$$

if and only if $k \le 1$, $p = 0$ or $p = 1$.

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which notes that the plug-in estimate is biased; the
equality cases are derived here. -/
theorem integral_plugInPassAtK_eq_iff {n k : ℕ} (hn : 1 ≤ n) (p : I) :
    ∫ c, plugInPassAtK n k c ∂Bin(n, p) = passAtK k p ↔ k ≤ 1 ∨ p = 0 ∨ p = 1 := by
  rw [integral_plugInPassAtK, passAtK, sub_right_inj]
  have hmean := sum_binomial_weights_smul_one_sub hn p
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro h
    by_contra hne
    simp only [not_or, not_le] at hne
    obtain ⟨hk, hp0, hp1⟩ := hne
    have hp0' : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h0 => hp0 (Subtype.ext h0.symm))
    have hp1' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h1 => hp1 (Subtype.ext h1))
    have hw : ∀ c ∈ Iic n, (0 : ℝ) < (n.choose c : ℝ) * (p : ℝ) ^ c * (1 - p) ^ (n - c) :=
      fun c hc => by
        have := Nat.choose_pos (mem_Iic.mp hc)
        have : (0 : ℝ) < 1 - p := sub_pos.mpr hp1'
        positivity
    have key := (strictConvexOn_pow (by omega : 2 ≤ k)).map_sum_eq_iff_of_pos hw
      (sum_binomial_weights n p) fun c hc => one_sub_div_mem (n := n) hc
    rw [hmean] at key
    have := key.mp h.symm (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr le_rfl)
    simp [div_self hn'] at this
  · rintro (hk | rfl | rfl)
    · interval_cases k
      · simp [sum_binomial_weights]
      · simpa using hmean
    · rw [sum_eq_single 0 (fun c _ hc => by simp [hc]) (by simp)]
      simp
    · rw [sum_eq_single n (fun c hc hcn => by
          have : n - c ≠ 0 := by have := mem_Iic.mp hc; omega
          simp [this]) (by simp)]
      simp [div_self hn']

/-- **The plug-in estimate of pass@k is strictly biased low.** Let $n \ge 1$ and $k \ge 2$ be
integers, let $0 < p < 1$, and let $c$ have the binomial law $\operatorname{Bin}(n, p)$. Then

$$\mathbb{E}\Bigl[1 - \Bigl(1 - \frac{c}{n}\Bigr)^k\Bigr] < 1 - (1 - p)^k.$$

Source: [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating], which notes that the plug-in estimate is biased; the
direction of the bias and this strict inequality are derived here. -/
theorem integral_plugInPassAtK_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : ∫ c, plugInPassAtK n k c ∂Bin(n, p) < passAtK k p := by
  refine (integral_plugInPassAtK_le n k p).lt_of_ne fun h => ?_
  rcases (integral_plugInPassAtK_eq_iff hn p).mp h with h | rfl | rfl
  · omega
  · simp at hp0
  · simp at hp1

end Cslib.MachineLearning.VerifiableRewards
