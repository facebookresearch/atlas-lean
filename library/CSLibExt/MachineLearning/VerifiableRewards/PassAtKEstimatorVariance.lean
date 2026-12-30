/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import MathlibExt.Probability.Distributions.Hypergeometric
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The variance of the pass@k estimator

From $n$ answers to one question, $c$ of them right, the unbiased estimate $1 - \binom{n -
c}{k}/\binom{n}{k}$ of pass@$k$ reuses every answer in many groups of $k$. How noisy is it?

Its variance is, exactly, $\sum_{j=0}^{k} \binom{k}{j}\binom{n-k}{k-j}\binom{n}{k}^{-1} q^{2k-j}(1 -
q^j)$ with $q = 1 - p$. It lies between $(k^2/n)\, p\, q^{2k-1}$ and $(k/n)\, \mathrm{pass@}k\,(1 -
\mathrm{pass@}k)$, and $n$ times it tends to $k^2 p\, q^{2k-1}$ as $n \to \infty$.

**Setting.** The number $c$ of right answers has the binomial law $\operatorname{Bin}(n, p)$ with $p
\in [0, 1]$, and $1 \le k \le n$ for the bounds.

* `variance_passAtKEstimator`: the variance as a finite sum over the overlap $j$ of two groups.
* `variance_passAtKEstimator_bounds`: the two bounds.
* `tendsto_mul_variance_passAtKEstimator`: the limit of $n$ times the variance.

**Example.** With a thousand answers and groups of ten the variance is at most $1/400$ for every $p$
(see the tests).

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Annals of
  Mathematical Statistics 19 (1948).
* M. Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374 (2021).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Cslib.MachineLearning.VerifiableRewards.PassAtKEstimatorVariance

open Cslib.MachineLearning.VerifiableRewards

/-! ### Overlaps of two subsets -/

-- The square of a binomial coefficient through the overlap of two subsets.
private theorem choose_sq (m k : ℕ) :
    m.choose k ^ 2 = ∑ j ∈ range (k + 1), k.choose j * (2 * k - j).choose k *
      m.choose (2 * k - j) := by
  have hcomb : ∀ j ∈ range (k + 1), k.choose j * (2 * k - j).choose k * m.choose (2 * k - j) =
      m.choose k * (k.choose j * (m - k).choose (k - j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    have h := Nat.choose_mul (n := m) (k := 2 * k - j) (s := k) (by omega)
    rw [show 2 * k - j - k = k - j by omega] at h
    calc k.choose j * (2 * k - j).choose k * m.choose (2 * k - j)
        = k.choose j * (m.choose (2 * k - j) * (2 * k - j).choose k) := by ring
      _ = m.choose k * (k.choose j * (m - k).choose (k - j)) := by rw [h]; ring
  rw [sum_congr rfl hcomb, ← mul_sum, sq]
  rcases le_or_gt k m with hkm | hkm
  · congr 1
    have hv := Nat.add_choose_eq k (m - k) k
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, show k + (m - k) = m by omega] at hv
    exact hv
  · rw [Nat.choose_eq_zero_of_lt hkm, zero_mul, zero_mul]

-- The two forms of the count of pairs of subsets with a given overlap.
private theorem choose_mul_choose_mul_choose_eq (m k j : ℕ) (hj : j ≤ k) :
    k.choose j * (2 * k - j).choose k * m.choose (2 * k - j) =
      m.choose k * (k.choose j * (m - k).choose (k - j)) := by
  have h := Nat.choose_mul (n := m) (k := 2 * k - j) (s := k) (by omega)
  rw [show 2 * k - j - k = k - j by omega] at h
  calc k.choose j * (2 * k - j).choose k * m.choose (2 * k - j)
      = k.choose j * (m.choose (2 * k - j) * (2 * k - j).choose k) := by ring
    _ = m.choose k * (k.choose j * (m - k).choose (k - j)) := by rw [h]; ring

/-! ### The variance -/

variable {n k : ℕ}

-- The second moment of the number of groups of k failures.
private theorem integral_choose_sq (p : I) :
    ∫ c, ((n - c).choose k : ℝ) ^ 2 ∂Bin(n, p) =
      n.choose k * ∑ j ∈ range (k + 1),
        (k.choose j * (n - k).choose (k - j) : ℝ) * (1 - (p : ℝ)) ^ (2 * k - j) := by
  have hsq : ∀ c : ℕ, ((n - c).choose k : ℝ) ^ 2 = ∑ j ∈ range (k + 1),
      (k.choose j * (2 * k - j).choose k : ℝ) * ((n - c).choose (2 * k - j) : ℝ) := by
    intro c
    exact_mod_cast choose_sq (n - c) k
  simp_rw [hsq]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_binomial _).const_mul _]
  simp_rw [integral_const_mul, integral_choose_sub_binomial, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have h := choose_mul_choose_mul_choose_eq n k j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have h' : (k.choose j * (2 * k - j).choose k : ℝ) * n.choose (2 * k - j) =
      n.choose k * (k.choose j * (n - k).choose (k - j)) := by exact_mod_cast h
  rw [← mul_assoc, h']
  ring

/-- **For $0 \le k \le n$ the unbiased pass@$k$ estimator from $n$ binomial attempts of success $p$
has variance $\sum_{j=0}^{k} \binom{k}{j}\binom{n-k}{k-j}\binom{n}{k}^{-1} q^{2k-j}(1 - q^j)$ with
$q = 1 - p$.** Let $0 \le k \le n$, $p \in [0, 1]$, $q = 1 - p$, and let $c$ have the binomial law
$\operatorname{Bin}(n, p)$, the number of right answers among $n$ independent attempts that are each
right with probability $p$. The estimator $1 - \binom{n - c}{k}/\binom{n}{k}$ of pass@$k$ has
variance

$$\sum_{j=0}^{k} h(j)\, q^{2k-j}\bigl(1 - q^{j}\bigr), \qquad
  h(j) = \frac{\binom{k}{j}\binom{n-k}{k-j}}{\binom{n}{k}}.$$

The weight $h(j)$ is the hypergeometric mass function: the probability that two groups of $k$ of the
$n$ attempts, one fixed and one drawn uniformly, share exactly $j$ attempts. The factor
$q^{2k-j}(1 - q^{j})$ stands for the covariance of the indicators of a right answer in two groups
that share $j$ attempts. The term $j = 0$ is $0$, and for $k = 0$ the variance is $0$.

Source: in substance, the variance formula of U-statistics of W. Hoeffding, *A class of statistics
with asymptotically normal distribution*, Annals of Mathematical Statistics 19 (1948), for the
kernel that is $1$ when a group of $k$ attempts contains a right answer; the estimator is that of M.
Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374 (2021). Derived
here: the closed form for this kernel, with its proof. -/
theorem variance_passAtKEstimator (hk : k ≤ n) (p : I) :
    Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)] =
      ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
        ((1 - (p : ℝ)) ^ (2 * k - j) * (1 - (1 - (p : ℝ)) ^ j)) := by
  have hw : ∀ j ∈ range (k + 1),
      hypergeometricReal n k k j = (k.choose j * (n - k).choose (k - j) : ℝ) / n.choose k :=
    fun j hj ↦ hypergeometricReal_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [sum_congr rfl fun j hj ↦ by rw [hw j hj]]
  set q := 1 - (p : ℝ) with hq
  have hN : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hmem : MemLp (fun c ↦ passAtKEstimator n k c) 2 Bin(n, p) :=
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun c ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [passAtKEstimator_nonneg n k c], passAtKEstimator_le_one n k c⟩)
  rw [variance_eq_sub hmem, integral_passAtKEstimator hk p]
  -- the second moment of the estimate
  have hpt : ∀ c, ((fun c ↦ passAtKEstimator n k c) ^ 2) c = 1 -
      (2 / n.choose k) * ((n - c).choose k : ℝ) +
        (1 / n.choose k ^ 2) * ((n - c).choose k : ℝ) ^ 2 := by
    intro c
    simp only [Pi.pow_apply, passAtKEstimator]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_sub (integrable_binomial _) (integrable_binomial _), integral_const,
    integral_const_mul, integral_const_mul, integral_choose_sub_binomial, integral_choose_sq]
  simp only [probReal_univ, smul_eq_mul, one_mul, passAtK]
  rw [← hq]
  -- the sum form
  have hsum : ∑ j ∈ range (k + 1), (k.choose j * (n - k).choose (k - j) : ℝ) / n.choose k = 1 :=
    by
    rw [← sum_hypergeometricReal hk hk]
    exact sum_congr rfl fun j hj ↦ (hw j hj).symm
  have hterm : ∀ j ∈ range (k + 1), (k.choose j * (n - k).choose (k - j) : ℝ) / n.choose k *
      (q ^ (2 * k - j) * (1 - q ^ j)) =
        (k.choose j * (n - k).choose (k - j) : ℝ) / n.choose k * q ^ (2 * k - j) -
          (k.choose j * (n - k).choose (k - j) : ℝ) / n.choose k * q ^ (2 * k) := by
    intro j hj
    have hj' : 2 * k - j + j = 2 * k := by have := mem_range.mp hj; omega
    rw [← hj', pow_add, Nat.add_sub_cancel]
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul, hsum]
  have hdiv : ∑ x ∈ range (k + 1), (k.choose x * (n - k).choose (k - x) : ℝ) / n.choose k *
      q ^ (2 * k - x) = (1 / n.choose k) *
        ∑ j ∈ range (k + 1), (k.choose j * (n - k).choose (k - j) : ℝ) * q ^ (2 * k - j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hdiv, show 2 * k = k + k by ring, pow_add]
  field_simp
  ring

/-! ### Bounds -/

-- The covariance of two groups that share j answers, from below.
private theorem mul_zeta_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {j : ℕ} (hjk : j ≤ k)
    (hk1 : 1 ≤ k) :
    j * (q ^ (2 * k - 1) * (1 - q)) ≤ q ^ (2 * k - j) * (1 - q ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hgeom := mul_neg_geom_sum q j
  have hlow : (j : ℝ) * q ^ (j - 1) ≤ ∑ i ∈ range j, q ^ i := by
    have := card_nsmul_le_sum (range j) (fun i ↦ q ^ i) (q ^ (j - 1)) fun i hi ↦
      pow_le_pow_of_le_one hq0 hq1 (by have := mem_range.mp hi; omega)
    simpa [card_range, nsmul_eq_mul] using this
  have hpow : q ^ (2 * k - j) * q ^ (j - 1) = q ^ (2 * k - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [← hgeom]
  have h1 : 0 ≤ q ^ (2 * k - j) * (1 - q) := mul_nonneg (pow_nonneg hq0 _) (by linarith)
  calc (j : ℝ) * (q ^ (2 * k - 1) * (1 - q))
      = q ^ (2 * k - j) * (1 - q) * (j * q ^ (j - 1)) := by rw [← hpow]; ring
    _ ≤ q ^ (2 * k - j) * (1 - q) * ∑ i ∈ range j, q ^ i := mul_le_mul_of_nonneg_left hlow h1
    _ = q ^ (2 * k - j) * ((1 - q) * ∑ i ∈ range j, q ^ i) := by ring

-- The covariance of two groups that share j answers, from above.
private theorem mul_zeta_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {j : ℕ} (hjk : j ≤ k) :
    k * (q ^ (2 * k - j) * (1 - q ^ j)) ≤ j * (q ^ k * (1 - q ^ k)) := by
  set a := k - j with ha
  -- the geometric sums below and above a
  set R := ∑ i ∈ range a, q ^ i
  set S := ∑ i ∈ Ico a k, q ^ i
  have hRS : R + S = ∑ i ∈ range k, q ^ i := sum_range_add_sum_Ico _ (by omega)
  have hR := mul_neg_geom_sum q a
  have hK := mul_neg_geom_sum q k
  have hSle : S ≤ (k - a : ℕ) * q ^ a := by
    have := sum_le_card_nsmul (Ico a k) (fun i ↦ q ^ i) (q ^ a) fun i hi ↦
      pow_le_pow_of_le_one hq0 hq1 (mem_Ico.mp hi).1
    simpa [Nat.card_Ico, nsmul_eq_mul] using this
  have hRge : (a : ℝ) * q ^ a ≤ R := by
    have := card_nsmul_le_sum (range a) (fun i ↦ q ^ i) (q ^ a) fun i hi ↦
      pow_le_pow_of_le_one hq0 hq1 (mem_range.mp hi).le
    simpa [card_range, nsmul_eq_mul] using this
  have hkey : (a : ℝ) * S ≤ (k - a : ℕ) * R := by
    have h1 : (a : ℝ) * S ≤ a * ((k - a : ℕ) * q ^ a) :=
      mul_le_mul_of_nonneg_left hSle (Nat.cast_nonneg a)
    have h2 : ((k - a : ℕ) : ℝ) * (a * q ^ a) ≤ (k - a : ℕ) * R :=
      mul_le_mul_of_nonneg_left hRge (Nat.cast_nonneg _)
    nlinarith
  have hj : j = k - a := by omega
  have hpow : q ^ (2 * k - j) = q ^ k * q ^ a := by rw [← pow_add]; congr 1; omega
  have hpowj : q ^ a * q ^ j = q ^ k := by rw [← pow_add]; congr 1; omega
  -- q^a − q^k = (1 − q) S and 1 − q^k = (1 − q)(R + S)
  have hdiff : q ^ a * (1 - q ^ j) = (1 - q) * S := by
    have : (1 - q) * S = (1 - q ^ k) - (1 - q ^ a) := by
      rw [← hK, ← hR, ← hRS]; ring
    rw [this, mul_sub, mul_one, hpowj]; ring
  have hcast : ((k - a : ℕ) : ℝ) = j := by rw [hj]
  rw [hcast] at hkey
  rw [hpow, mul_assoc, hdiff, ← hK, ← hRS]
  have hq' : 0 ≤ 1 - q := by linarith
  have hk' : (k : ℝ) = a + j := by rw [hj]; push_cast [show a ≤ k by omega]; ring
  rw [hk']
  have hqk : 0 ≤ q ^ k := pow_nonneg hq0 k
  nlinarith [mul_nonneg hqk hq', mul_le_mul_of_nonneg_left hkey (mul_nonneg hqk hq')]

/-- **For $1 \le k \le n$ the variance of the unbiased pass@$k$ estimator from $n$ binomial attempts
of success $p$ lies between $(k^2/n)\, p\, (1 - p)^{2k-1}$ and
$(k/n)\, \mathrm{pass@}k\,(1 - \mathrm{pass@}k)$.** Let $1 \le k \le n$, $p \in [0, 1]$, and let $c$
have the binomial law $\operatorname{Bin}(n, p)$, the number of right answers among $n$ independent
attempts that are each right with probability $p$. The estimator $1 - \binom{n - c}{k}/\binom{n}{k}$
has $$\frac{k^2}{n}\, p\, (1 - p)^{2k-1} \le \operatorname{Var} \le \frac{k}{n}\,
\mathrm{pass@}k(p)\bigl(1 - \mathrm{pass@}k(p)\bigr),$$ with $\mathrm{pass@}k(p) = 1 - (1 - p)^k$.
For $k = 1$ both bounds equal $p(1 - p)/n$; for $p \in \{0, 1\}$ both are $0$.

Source: derived here, from the variance as a sum over the overlap of two groups of $k$ attempts, in
substance the formula of W. Hoeffding, *A class of statistics with asymptotically normal
distribution*, Annals of Mathematical Statistics 19 (1948). -/
theorem variance_passAtKEstimator_bounds (hk1 : 1 ≤ k) (hk : k ≤ n) (p : I) :
    (k : ℝ) ^ 2 / n * p * (1 - (p : ℝ)) ^ (2 * k - 1) ≤
        Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)] ∧
      Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)] ≤
        (k : ℝ) / n * passAtK k p * (1 - passAtK k p) := by
  set q := 1 - (p : ℝ) with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith [p.2.2]
  have hq1 : q ≤ 1 := by rw [hq]; linarith [p.2.1]
  have hw : ∀ j, 0 ≤ hypergeometricReal n k k j := hypergeometricReal_nonneg n k k
  have hmean : ∑ j ∈ range (k + 1), (j : ℝ) * hypergeometricReal n k k j = (k : ℝ) ^ 2 / n := by
    rw [sum_mul_hypergeometricReal (by omega) hk hk]; ring
  rw [variance_passAtKEstimator hk p, ← hq]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  constructor
  · have hp : (p : ℝ) = 1 - q := by rw [hq]; ring
    calc (k : ℝ) ^ 2 / n * p * q ^ (2 * k - 1)
        = ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
            (j * (q ^ (2 * k - 1) * (1 - q))) := by
          rw [hp, ← hmean, sum_mul, sum_mul]
          exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (mul_zeta_one_le hq0 hq1 (Nat.lt_succ_iff.mp (mem_range.mp hj)) hk1) (hw j)
  · have hpass : passAtK k p = 1 - q ^ k := by rw [passAtK, hq]
    calc ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
          (q ^ (2 * k - j) * (1 - q ^ j))
        ≤ ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
            (j * (q ^ k * (1 - q ^ k)) / k) := sum_le_sum fun j hj ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hw j)
          rw [le_div_iff₀ hkR, mul_comm]
          exact mul_zeta_le hq0 hq1 (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = (k : ℝ) / n * passAtK k p * (1 - passAtK k p) := by
          rw [hpass]
          have : ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
              (j * (q ^ k * (1 - q ^ k)) / k) = (∑ j ∈ range (k + 1), (j : ℝ) *
                hypergeometricReal n k k j) *
                  (q ^ k * (1 - q ^ k) / k) := by
            rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by ring
          rw [this, hmean]
          field_simp
          ring

/-- **For $k \ge 1$, $n$ times the variance of the unbiased pass@$k$ estimator from $n$ binomial
attempts of success $p$ tends to $k^2 p (1 - p)^{2k-1}$ as $n \to \infty$.** Let $k \ge 1$ and
$p \in [0, 1]$, and for every $n$ let $c$ have the binomial law $\operatorname{Bin}(n, p)$, the
number of right answers among $n$ independent attempts that are each right with probability $p$. As
$n \to \infty$, $n$ times the variance of $1 - \binom{n - c}{k}/\binom{n}{k}$ tends to
$k^2 p (1 - p)^{2k-1}$.

Source: derived here, with its proof. -/
theorem tendsto_mul_variance_passAtKEstimator (hk1 : 1 ≤ k) (p : I) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)]) atTop
      (𝓝 ((k : ℝ) ^ 2 * p * (1 - (p : ℝ)) ^ (2 * k - 1))) := by
  set q := 1 - (p : ℝ) with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith [p.2.2]
  have hq1 : q ≤ 1 := by rw [hq]; linarith [p.2.1]
  set L := (k : ℝ) ^ 2 * p * q ^ (2 * k - 1) with hL
  -- squeeze between L and L + 2 C(k, 2)² / (n - 1)
  have hlow : ∀ n : ℕ, k ≤ n → L ≤ n * Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)] := by
    intro n hkn
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := (variance_passAtKEstimator_bounds hk1 hkn p).1
    rw [← hq] at this
    rw [hL]
    calc (k : ℝ) ^ 2 * p * q ^ (2 * k - 1) = n * ((k : ℝ) ^ 2 / n * p * q ^ (2 * k - 1)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hn.le
  have hup : ∀ n : ℕ, max k 2 ≤ n →
      n * Var[fun c ↦ passAtKEstimator n k c; Bin(n, p)] ≤
        L + n * ((k.choose 2 : ℝ) ^ 2 / n.choose 2) := by
    intro n hn
    have hkn : k ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hw : ∀ j, 0 ≤ hypergeometricReal n k k j := hypergeometricReal_nonneg n k k
    -- the covariance of two groups is at most j ζ₁ + C(j, 2)
    have hz : ∀ j ∈ range (k + 1), q ^ (2 * k - j) * (1 - q ^ j) ≤
        j * (q ^ (2 * k - 1) * (1 - q)) + (j.choose 2 : ℝ) := by
      intro j hj
      rcases lt_or_ge j 2 with hj2 | hj2
      · interval_cases j
        · simp
        · simp
      · have h1 : q ^ (2 * k - j) * (1 - q ^ j) ≤ 1 := by
          have := pow_le_one₀ hq0 hq1 (n := 2 * k - j)
          have := pow_nonneg hq0 j
          nlinarith [pow_nonneg hq0 (2 * k - j)]
        have h2 : (1 : ℝ) ≤ j.choose 2 := by
          exact_mod_cast Nat.choose_pos hj2
        have h3 : 0 ≤ (j : ℝ) * (q ^ (2 * k - 1) * (1 - q)) :=
          mul_nonneg (Nat.cast_nonneg j) (mul_nonneg (pow_nonneg hq0 _) (by linarith))
        linarith
    have hvar := variance_passAtKEstimator (n := n) hkn p
    rw [← hq] at hvar
    rw [hvar]
    have hsum : ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
        (q ^ (2 * k - j) * (1 - q ^ j)) ≤ (∑ j ∈ range (k + 1), (j : ℝ) *
          hypergeometricReal n k k j) *
            (q ^ (2 * k - 1) * (1 - q)) + ∑ j ∈ range (k + 1), (j.choose 2 : ℝ) *
              hypergeometricReal n k k j := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun j hj ↦ by nlinarith [mul_le_mul_of_nonneg_left (hz j hj) (hw j)]
    have hmean : ∑ j ∈ range (k + 1), (j : ℝ) * hypergeometricReal n k k j = (k : ℝ) ^ 2 / n :=
      by rw [sum_mul_hypergeometricReal (by omega) hkn hkn]; ring
    have hfact : ∑ j ∈ range (k + 1), (j.choose 2 : ℝ) * hypergeometricReal n k k j =
        (k.choose 2 : ℝ) ^ 2 / n.choose 2 := by
      have h := sum_mul_sub_one_mul_hypergeometricReal (N := n) (K := k) (n := k) (by omega)
        hkn hkn
      have hsplit : ∑ j ∈ range (k + 1), (j.choose 2 : ℝ) * hypergeometricReal n k k j =
          (∑ j ∈ range (k + 1), (j : ℝ) * ((j : ℝ) - 1) * hypergeometricReal n k k j) / 2 := by
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ by rw [Nat.cast_choose_two]; ring
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      rw [hsplit, h, Nat.cast_choose_two, Nat.cast_choose_two]
      field_simp
    rw [hmean, hfact] at hsum
    have hp : (p : ℝ) = 1 - q := by rw [hq]; ring
    calc (n : ℝ) * ∑ j ∈ range (k + 1), hypergeometricReal n k k j *
          (q ^ (2 * k - j) * (1 - q ^ j))
        ≤ n * ((k : ℝ) ^ 2 / n * (q ^ (2 * k - 1) * (1 - q)) +
            (k.choose 2 : ℝ) ^ 2 / n.choose 2) := mul_le_mul_of_nonneg_left hsum hnR.le
      _ = L + n * ((k.choose 2 : ℝ) ^ 2 / n.choose 2) := by
          rw [hL, hp]; field_simp
  -- the rest tends to zero
  have hrem : Tendsto (fun n : ℕ ↦ L + n * ((k.choose 2 : ℝ) ^ 2 / n.choose 2)) atTop (𝓝 L) := by
    have h : Tendsto (fun n : ℕ ↦ (2 * (k.choose 2 : ℝ) ^ 2) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
    have h' := h.const_add L
    rw [add_zero] at h'
    refine h'.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hc : (n.choose 2 : ℝ) = n * (n - 1) / 2 := by
      rw [Nat.cast_choose_two]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    change L + 2 * (k.choose 2 : ℝ) ^ 2 / ((n : ℝ) - 1) =
      L + n * ((k.choose 2 : ℝ) ^ 2 / n.choose 2)
    rw [hc]
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem
    (eventually_atTop.mpr ⟨k, hlow⟩) (eventually_atTop.mpr ⟨max k 2, hup⟩)

end Cslib.MachineLearning.VerifiableRewards.PassAtKEstimatorVariance
