/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The largest of several draws from several laws

Several draws are made from several laws and only the largest value counts. Which law should the
draws come from? The law of largest mean can be the wrong one, and one law may not be enough. A
reading: answers to a problem are sampled from several models and only the best answer counts.

The values are given on levels $0, 1, \dots, K$ with values $v_0, \dots, v_K$. For every law $i$ of
a finite set, $n_i$ levels are drawn independently from the weights $p_i$, and $M(n)$ is the
expected value of the highest level drawn (level $0$ when nothing is drawn). With nondecreasing
values this is the expected largest value. Write $F_i(k) = \sum_{j \le k} p_i(j)$.

* `expectedBest_eq`: for weights summing to one,
  $M(n) = v_0 + \sum_{k < K} (v_{k+1} - v_k)(1 - \prod_i F_i(k)^{n_i})$.
* `expectedBest_gain`: for laws and nondecreasing values, one more draw from any law never lowers
  $M$, and its gain does not grow when another draw is added first.
* `expectedBest_le_single`: for laws and nondecreasing values, if the distribution function of one
  law is at most those of all the laws at every level, no division of the draws does better than all
  the draws from this law.
* `safe_and_risky`: a law that always gives $c$ and a law that gives $v$ with probability $p$ and
  $0$ otherwise. With $l$ draws of the second, $M = c + (v - c)(1 - (1 - p)^l)$ with at least one
  draw of the first and $M = v (1 - (1 - p)^l)$ with none. One draw of the first and $N$ of the
  second against $N + 1$ of the second differ by $(1 - p)^N (c - p v)$. So for $c \le v$ and $0 \le
  p \le 1$ a best division of $N + 1$ draws has one draw of the first when $p v \le c$ and none when
  $c \le p v$: the choice of the law of largest mean decides only about one draw.
* `eventually_lt`: for laws and nondecreasing values, many draws from a law that can reach a higher
  value beat as many draws from a law that cannot, whatever the means; with the same highest level,
  of larger value than the level below it, the law that reaches it with the larger probability wins
  for every large number of draws.

## Implementation notes

The draws are the assignments of a level to each element of $\Sigma_i \{0, \dots, n_i - 1\}$,
weighted by the product of their weights. The highest level drawn is the supremum of the
assignment, so the value read is the largest value drawn when the values are nondecreasing.
Comparisons of allocations add one draw with a single-point vector, or put all draws on one law.

## References

* V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New Model of Exploration Applied
  to Search Heuristic Selection*, AAAI 2005 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.MaximumOfDrawsFromSeveralLaws

open Finset Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

-- The weight of the levels up to `k` under the weights `q`.
@[nolint docBlame]
noncomputable def cdf (q : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ := ∑ j ∈ Iic k, q j

-- The expected value of the highest level drawn, when `n i` levels are drawn independently from
-- the weights `p i` for every `i`; with no draw the highest level is `0`.
@[nolint docBlame]
noncomputable def expectedBest (p : ι → Fin (K + 1) → ℝ) (v : Fin (K + 1) → ℝ) (n : ι → ℕ) :
    ℝ :=
  ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
    FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω * v (univ.sup ω)

/-! ### The formula -/

-- The value of a level is the value of level `0` plus the steps below it.
private lemma sum_castSucc_lt (v : Fin (K + 1) → ℝ) (a : Fin (K + 1)) :
    ∑ k : Fin K, (if k.castSucc < a then v k.succ - v k.castSucc else 0) = v a - v 0 := by
  induction K with
  | zero =>
    rw [Fin.fin_one_eq_zero a]
    simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last =>
      have h := ih (fun k => v k.castSucc) (Fin.last K)
      simp only [Fin.castSucc_lt_last, ite_true, Fin.succ_castSucc, Fin.succ_last] at h ⊢
      rw [h, Fin.castSucc_zero]
      ring
    | cast a =>
      have h := ih (fun k => v k.castSucc) a
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.succ_castSucc] at h ⊢
      rw [h, Fin.castSucc_zero]
      simp [not_lt.2 (Fin.le_last a)]

-- The total weight of the draws whose levels are all at most `k`.
private lemma sum_productMass_sup_le (p : ι → Fin (K + 1) → ℝ) (n : ι → ℕ) (k : Fin (K + 1)) :
    ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
      FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω *
        (if univ.sup ω ≤ k then 1 else 0) = ∏ i, cdf (p i) k ^ n i := by
  have h : ∀ ω : (Σ i, Fin (n i)) → Fin (K + 1),
      FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω *
        (if univ.sup ω ≤ k then (1 : ℝ) else 0) =
      ∏ s, (p s.1 (ω s) * if ω s ≤ k then 1 else 0) := by
    intro ω
    rw [prod_mul_distrib, Fintype.prod_boole]
    simp only [FiniteStatisticalDistance.productMass, Finset.sup_le_iff, mem_univ, true_implies]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (s : Σ i, Fin (n i)) (y : Fin (K + 1)) =>
    p s.1 y * if y ≤ k then (1 : ℝ) else 0)]
  have hc : ∀ i, ∑ y, (p i y * if y ≤ k then (1 : ℝ) else 0) = cdf (p i) k := by
    intro i
    simp only [mul_ite, mul_one, mul_zero, cdf]
    rw [← sum_filter]
    congr 1
    ext y
    simp
  rw [Fintype.prod_sigma]
  simp only [hc, prod_const, card_univ, Fintype.card_fin]

/-- **For weights that sum to one, the mean value of the highest level among $n_i$ draws from each
$p_i$ is $v_0 + \sum_{k=0}^{K-1} (v_{k+1} - v_k)(1 - \prod_i F_i(k)^{n_i})$, with $F_i(k)$ the
weight of the levels up to $k$ under $p_i$.** Let $i$ range over a finite set. For every $i$ let
$p_i$ be real weights on the levels $0, 1, \dots, K$ with $\sum_k p_i(k) = 1$ and let $n_i \ge 0$ be
a number of draws. Let $v_0, \dots, v_K$ be real values of the levels. Let $M(n)$ be the weighted
mean
$$M(n) = \sum_\omega \prod_s p_{i(s)}(\omega_s)\, v_{\max_s \omega_s},$$
where $\omega$ runs over the assignments of a level to each draw $s$, $i(s)$ is the index of the
weights from which the draw $s$ is made, and the highest level is $0$ when there is no draw. Let
$F_i(k) = \sum_{j \le k} p_i(j)$. Then
$$M(n) = v_0 + \sum_{k=0}^{K-1} (v_{k+1} - v_k)\Bigl(1 - \prod_i F_i(k)^{n_i}\Bigr).$$

The weights need not be nonnegative. When they are, $M(n)$ is the expected value of the highest
level of independent draws from the laws $p_i$, and for $v_0 \le \dots \le v_K$ it is the expected
largest value.

Source: derived here. Background: V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New
Model of Exploration Applied to Search Heuristic Selection*, AAAI 2005 (not read; unverified). -/
theorem expectedBest_eq (p : ι → Fin (K + 1) → ℝ) (hp : ∀ l, ∑ k, p l k = 1)
    (v : Fin (K + 1) → ℝ) (n : ι → ℕ) :
    expectedBest p v n = v 0 + ∑ k : Fin K, (v k.succ - v k.castSucc) *
      (1 - ∏ i, cdf (p i) k.castSucc ^ n i) := by
  have h1 : ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
      FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω = 1 :=
    FiniteStatisticalDistance.sum_productMass_eq_one (A := fun _ => Fin (K + 1))
      (p := fun s : (Σ i, Fin (n i)) => p s.1) fun s => hp s.1
  have hv : ∀ ω : (Σ i, Fin (n i)) → Fin (K + 1), v (univ.sup ω) = v 0 +
      ∑ k : Fin K, ((v k.succ - v k.castSucc) -
        (v k.succ - v k.castSucc) * if univ.sup ω ≤ k.castSucc then 1 else 0) := by
    intro ω
    rw [← sub_eq_iff_eq_add', ← sum_castSucc_lt v (univ.sup ω)]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k.castSucc < univ.sup ω
    · simp [hk, not_le.2 hk]
    · simp [hk, not_lt.1 hk]
  unfold expectedBest
  simp_rw [hv, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h2 := sum_productMass_sup_le p n k.castSucc
  calc ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
        FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω *
          ((v k.succ - v k.castSucc) -
            (v k.succ - v k.castSucc) * if univ.sup ω ≤ k.castSucc then 1 else 0)
      = (v k.succ - v k.castSucc) *
          ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
          FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω -
        (v k.succ - v k.castSucc) * ∑ ω : (Σ i, Fin (n i)) → Fin (K + 1),
          FiniteStatisticalDistance.productMass (fun s : (Σ i, Fin (n i)) => p s.1) ω *
            (if univ.sup ω ≤ k.castSucc then 1 else 0) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun ω _ => ?_
        ring
    _ = (v k.succ - v k.castSucc) * (1 - ∏ i, cdf (p i) k.castSucc ^ n i) := by
        rw [h1, h2]
        ring

/-! ### Gains of further draws -/

-- The steps of nondecreasing values are nonnegative.
private lemma step_nonneg {v : Fin (K + 1) → ℝ} (hv : Monotone v) (k : Fin K) :
    0 ≤ v k.succ - v k.castSucc :=
  sub_nonneg.2 (hv (show k.castSucc < k.succ from Fin.castSucc_lt_succ).le)

-- The weight of the levels up to `k` is nonnegative for nonnegative weights.
private lemma cdf_nonneg {q : Fin (K + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (k : Fin (K + 1)) :
    0 ≤ cdf q k :=
  sum_nonneg fun j _ => hq0 j

-- The weight of the levels up to `k` is at most one for a law.
private lemma cdf_le_one {q : Fin (K + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (k : Fin (K + 1)) : cdf q k ≤ 1 :=
  hq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hq0 j

-- One more draw from the law `i` multiplies the product by the factor of `i`.
private lemma prod_pow_add_single (F : ι → ℝ) (n : ι → ℕ) (i : ι) :
    ∏ l, F l ^ ((n + Pi.single i 1 : ι → ℕ) l) = (∏ l, F l ^ n l) * F i := by
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i fun l hl => by simp [hl]]
  simp

-- The gain of one more draw from the law `i`.
private lemma expectedBest_add_single_sub (p : ι → Fin (K + 1) → ℝ) (hp : ∀ l, ∑ k, p l k = 1)
    (v : Fin (K + 1) → ℝ) (n : ι → ℕ) (i : ι) :
    expectedBest p v (n + Pi.single i 1) - expectedBest p v n =
      ∑ k : Fin K, (v k.succ - v k.castSucc) *
        ((∏ l, cdf (p l) k.castSucc ^ n l) * (1 - cdf (p i) k.castSucc)) := by
  rw [expectedBest_eq p hp, expectedBest_eq p hp, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_pow_add_single]
  ring

/-- **For probability laws and nondecreasing values, one more draw never lowers the expected largest
value, and its gain does not grow when another draw, from any of the laws, is added first.** Let $i$
range over a finite set. For every $i$ let $p_i$ be a probability law on the levels $0, 1, \dots,
K$, and let $v_0 \le v_1 \le \dots \le v_K$ be the values of the levels. For numbers of draws $n =
(n_i)$, let $M(n)$ be the expected largest value among $n_i$ draws from $p_i$ for every $i$, all
independent, and $v_0$ when there is no draw. Let $e_i$ be the vector with $1$ at $i$ and $0$
elsewhere. Then for every $n$ and all $i$ and $j$:

1. $M(n) \le M(n + e_i)$;
2. $M(n + e_j + e_i) - M(n + e_j) \le M(n + e_i) - M(n)$.

Source: derived here. Background: V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New
Model of Exploration Applied to Search Heuristic Selection*, AAAI 2005 (not read; unverified). -/
theorem expectedBest_gain {p : ι → Fin (K + 1) → ℝ} (hp0 : ∀ l k, 0 ≤ p l k)
    (hp : ∀ l, ∑ k, p l k = 1) {v : Fin (K + 1) → ℝ} (hv : Monotone v) (n : ι → ℕ) (a b : ι) :
    expectedBest p v n ≤ expectedBest p v (n + Pi.single a 1) ∧
    expectedBest p v (n + Pi.single b 1 + Pi.single a 1) - expectedBest p v (n + Pi.single b 1) ≤
      expectedBest p v (n + Pi.single a 1) - expectedBest p v n := by
  have hΔ : ∀ k : Fin K, 0 ≤ v k.succ - v k.castSucc := step_nonneg hv
  have hP : ∀ (n : ι → ℕ) (k : Fin K), 0 ≤ ∏ l, cdf (p l) k.castSucc ^ n l := fun n k =>
    prod_nonneg fun l _ => pow_nonneg (cdf_nonneg (hp0 l) _) _
  have h1 : ∀ k : Fin K, 0 ≤ 1 - cdf (p a) k.castSucc := fun k =>
    sub_nonneg.2 (cdf_le_one (hp0 a) (hp a) _)
  refine ⟨?_, ?_⟩
  · have h := expectedBest_add_single_sub p hp v n a
    have : 0 ≤ ∑ k : Fin K, (v k.succ - v k.castSucc) *
        ((∏ l, cdf (p l) k.castSucc ^ n l) * (1 - cdf (p a) k.castSucc)) :=
      sum_nonneg fun k _ => mul_nonneg (hΔ k) (mul_nonneg (hP n k) (h1 k))
    linarith
  · rw [expectedBest_add_single_sub p hp v _ a, expectedBest_add_single_sub p hp v n a]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hΔ k)
    refine mul_le_mul_of_nonneg_right ?_ (h1 k)
    rw [prod_pow_add_single]
    exact mul_le_of_le_one_right (hP n k) (cdf_le_one (hp0 b) (hp b) _)

/-! ### A dominating law -/

/-- **For probability laws and nondecreasing values, if the distribution function of one law is at
most those of all the laws at every level, then no division of the draws has a larger expected
largest value than the same number of draws, all from this law.** Let $i$ range over a finite set.
For every $i$ let $p_i$ be a probability law on the levels $0, 1, \dots, K$, and let $v_0 \le v_1
\le \dots \le v_K$ be the values of the levels. For numbers of draws $n = (n_i)$, let $M(n)$ be the
expected largest value among $n_i$ draws from $p_i$ for every $i$, all independent, and $v_0$ when
there is no draw. Let $F_i(k) = \sum_{j \le k} p_i(j)$, and let $e_i$ be the vector with $1$ at $i$
and $0$ elsewhere. If the index $a$ satisfies $F_a(k) \le F_i(k)$ for every $i$ and every level $k$,
then $M(n) \le M(N e_a)$ for every $n$, where $N = \sum_i n_i$.

Source: derived here. Background: V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New
Model of Exploration Applied to Search Heuristic Selection*, AAAI 2005 (not read; unverified). -/
theorem expectedBest_le_single {p : ι → Fin (K + 1) → ℝ} (hp0 : ∀ l k, 0 ≤ p l k)
    (hp : ∀ l, ∑ k, p l k = 1) {v : Fin (K + 1) → ℝ} (hv : Monotone v) {a : ι}
    (ha : ∀ l k, cdf (p a) k ≤ cdf (p l) k) (n : ι → ℕ) :
    expectedBest p v n ≤ expectedBest p v (Pi.single a (∑ i, n i)) := by
  rw [expectedBest_eq p hp, expectedBest_eq p hp]
  refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (step_nonneg hv k)
  refine sub_le_sub_left ?_ _
  rw [Fintype.prod_eq_single a fun l hl => by simp [hl], Pi.single_eq_same,
    ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (cdf_nonneg (hp0 a) _) _)
    fun i _ => pow_le_pow_left₀ (cdf_nonneg (hp0 a) _) (ha i _) _

/-! ### A safe and a risky law -/

-- Two laws on three levels: the first gives level `1` with weight one, the second gives level `0`
-- with weight `1 - p` and level `2` with weight `p`.
@[nolint docBlame]
noncomputable def safeRisky (p : ℝ) : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![1 - p, 0, p]]

-- The expected value of the highest level for the safe and the risky law.
private lemma expectedBest_safeRisky (c v p : ℝ) (k l : ℕ) :
    expectedBest (safeRisky p) ![0, c, v] ![k, l] =
      c * (1 - 0 ^ k * (1 - p) ^ l) + (v - c) * (1 - (1 - p) ^ l) := by
  have hsum : ∀ i, ∑ j, safeRisky p i j = 1 := by
    intro i
    fin_cases i <;> simp [safeRisky, Fin.sum_univ_three]
  have h0 : Iic (0 : Fin 3) = {0} := by decide
  have h1 : Iic (1 : Fin 3) = {0, 1} := by decide
  rw [expectedBest_eq _ hsum]
  simp [Fin.sum_univ_two, Fin.prod_univ_two, cdf, h0, h1, safeRisky]

/-- **Between a law that always gives $c$ and a law that gives $v \ge c$ with probability $p$ and
$0$ otherwise, a best division of $N + 1$ draws has one draw of the first when $p v \le c$, and none
when $c \le p v$.** Let $c$, $v$ and $p$ be real numbers. Take the levels $0, 1, 2$ with the values
$0, c, v$, and two laws on them: the first gives level $1$ the weight $1$, the second gives level
$2$ the weight $p$ and level $0$ the weight $1 - p$. Let $M(k, l)$ be the mean value of the highest
level when $k$ levels are drawn from the first and $l$ from the second, independently, with level
$0$ when there is no draw. Then:

1. $M(k, l) = c + (v - c)(1 - (1 - p)^l)$ for all $k \ge 1$ and $l \ge 0$;
2. $M(0, l) = v (1 - (1 - p)^l)$ for every $l \ge 0$;
3. $M(1, N) - M(0, N + 1) = (1 - p)^N (c - p v)$ for every $N \ge 0$;
4. if $c \le v$, $0 \le p \le 1$ and $p v \le c$, then $M(k, l) \le M(1, N)$ whenever $k + l = N +
   1$;
5. if $c \le v$, $0 \le p \le 1$ and $c \le p v$, then $M(k, l) \le M(0, k + l)$ for all $k, l \ge
   0$.

For $0 \le p \le 1$ and $0 \le c \le v$, $M(k, l)$ is the expected largest value drawn, and $0$ when
there is no draw.

Source: derived here. Background: V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New
Model of Exploration Applied to Search Heuristic Selection*, AAAI 2005 (not read; unverified). -/
theorem safe_and_risky (c v p : ℝ) :
    (∀ k l : ℕ, 1 ≤ k →
      expectedBest (safeRisky p) ![0, c, v] ![k, l] = c + (v - c) * (1 - (1 - p) ^ l)) ∧
    (∀ l : ℕ, expectedBest (safeRisky p) ![0, c, v] ![0, l] = v * (1 - (1 - p) ^ l)) ∧
    (∀ N : ℕ, expectedBest (safeRisky p) ![0, c, v] ![1, N] -
      expectedBest (safeRisky p) ![0, c, v] ![0, N + 1] = (1 - p) ^ N * (c - p * v)) ∧
    (c ≤ v → 0 ≤ p → p ≤ 1 → p * v ≤ c → ∀ k l N : ℕ, k + l = N + 1 →
      expectedBest (safeRisky p) ![0, c, v] ![k, l] ≤
        expectedBest (safeRisky p) ![0, c, v] ![1, N]) ∧
    (c ≤ v → 0 ≤ p → p ≤ 1 → c ≤ p * v → ∀ k l : ℕ,
      expectedBest (safeRisky p) ![0, c, v] ![k, l] ≤
        expectedBest (safeRisky p) ![0, c, v] ![0, k + l]) := by
  have hpos : ∀ k l : ℕ, 1 ≤ k →
      expectedBest (safeRisky p) ![0, c, v] ![k, l] = c + (v - c) * (1 - (1 - p) ^ l) := by
    intro k l hk
    rw [expectedBest_safeRisky, zero_pow (by omega)]
    ring
  have hzero : ∀ l : ℕ, expectedBest (safeRisky p) ![0, c, v] ![0, l] = v * (1 - (1 - p) ^ l) := by
    intro l
    rw [expectedBest_safeRisky, pow_zero]
    ring
  have hdiff : ∀ N : ℕ, expectedBest (safeRisky p) ![0, c, v] ![1, N] -
      expectedBest (safeRisky p) ![0, c, v] ![0, N + 1] = (1 - p) ^ N * (c - p * v) := by
    intro N
    rw [hpos 1 N le_rfl, hzero, pow_succ]
    ring
  -- With at least one safe draw, fewer risky draws give less.
  have hmono : c ≤ v → 0 ≤ p → p ≤ 1 → ∀ k l N : ℕ, 1 ≤ k → l ≤ N →
      expectedBest (safeRisky p) ![0, c, v] ![k, l] ≤
        expectedBest (safeRisky p) ![0, c, v] ![1, N] := by
    intro hcv hp0 hp1 k l N hk hl
    rw [hpos k l hk, hpos 1 N le_rfl]
    have := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - p) (by linarith) hl
    nlinarith
  refine ⟨hpos, hzero, hdiff, fun hcv hp0 hp1 hc k l N hkl => ?_, fun hcv hp0 hp1 hc k l => ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h := hdiff N
      have : 0 ≤ (1 - p) ^ N * (c - p * v) :=
        mul_nonneg (pow_nonneg (by linarith) N) (by linarith)
      rw [show l = N + 1 by omega]
      linarith
    · exact hmono hcv hp0 hp1 k l N hk (by omega)
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · obtain ⟨N, hN⟩ : ∃ N, k + l = N + 1 := ⟨k + l - 1, by omega⟩
      have h1 := hmono hcv hp0 hp1 k l N hk (by omega)
      have h2 := hdiff N
      have : (1 - p) ^ N * (c - p * v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) N) (by linarith)
      rw [hN]
      linarith

/-! ### Many draws from one law -/

-- The formula for draws from one law.
private lemma expectedBest_one (q : Fin (K + 1) → ℝ) (hq : ∑ k, q k = 1) (v : Fin (K + 1) → ℝ)
    (n : ℕ) :
    expectedBest (fun _ : Unit => q) v (fun _ => n) =
      v 0 + ∑ k : Fin K, (v k.succ - v k.castSucc) * (1 - cdf q k.castSucc ^ n) := by
  rw [expectedBest_eq _ fun _ => hq]
  simp

-- The weight of the levels up to `k` is `1` when no level above `k` has weight.
private lemma cdf_eq_one {r : Fin (K + 1) → ℝ} (hr : ∑ k, r k = 1) {k : Fin (K + 1)}
    (hk : ∀ j, k < j → r j = 0) : cdf r k = 1 := by
  rw [cdf, ← hr]
  exact sum_subset (subset_univ _) fun j _ hj => hk j (not_le.1 (by simpa using hj))

-- The weight of the levels below `t + 1` is `1 - r (t + 1)` when no level above `t + 1` has weight.
private lemma cdf_castSucc_eq {r : Fin (K + 1) → ℝ} (hr : ∑ k, r k = 1) {t : Fin K}
    (hk : ∀ j, t.succ < j → r j = 0) : cdf r t.castSucc = 1 - r t.succ := by
  rw [cdf, ← hr, ← sum_erase_eq_sub (mem_univ t.succ)]
  refine sum_subset (fun j hj => ?_) fun j hj hj' => hk j ?_
  · simp only [mem_Iic] at hj
    simp only [mem_erase, mem_univ, and_true]
    exact ne_of_lt (lt_of_le_of_lt hj (show t.castSucc < t.succ from Fin.castSucc_lt_succ))
  · simp only [mem_erase, mem_univ, and_true, mem_Iic, not_le] at hj hj'
    exact lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 hj') (Ne.symm hj)

-- The weight of the levels up to `k` is at most `1 - q a` for a level `a` above `k`.
private lemma cdf_le_one_sub {q : Fin (K + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    {k a : Fin (K + 1)} (hka : k < a) : cdf q k ≤ 1 - q a := by
  rw [cdf, ← hq, ← sum_erase_eq_sub (mem_univ a)]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hq0 j
  simp only [mem_Iic] at hj
  simp only [mem_erase, mem_univ, and_true]
  exact ne_of_lt (lt_of_le_of_lt hj hka)

-- Many draws from a law that charges the level `a` give nearly the value of `a`.
private lemma le_expectedBest_one {q : Fin (K + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    {v : Fin (K + 1) → ℝ} (hv : Monotone v) (a : Fin (K + 1)) (n : ℕ) :
    v a - (v a - v 0) * (1 - q a) ^ n ≤ expectedBest (fun _ : Unit => q) v (fun _ => n) := by
  rw [expectedBest_one q hq]
  have key : ∀ k : Fin K, (if k.castSucc < a then v k.succ - v k.castSucc else 0) *
      (1 - (1 - q a) ^ n) ≤ (v k.succ - v k.castSucc) * (1 - cdf q k.castSucc ^ n) := by
    intro k
    have hΔ : 0 ≤ v k.succ - v k.castSucc := step_nonneg hv k
    by_cases hk : k.castSucc < a
    · simp only [hk, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hΔ
      exact pow_le_pow_left₀ (cdf_nonneg hq0 _) (cdf_le_one_sub hq0 hq hk) n
    · simp only [hk, ↓reduceIte, zero_mul]
      exact mul_nonneg hΔ (sub_nonneg.2 (pow_le_one₀ (cdf_nonneg hq0 _) (cdf_le_one hq0 hq _)))
  have h := sum_le_sum fun k (_ : k ∈ univ) => key k
  rw [← sum_mul, sum_castSucc_lt] at h
  linarith

-- Draws from a law with no weight above the level `b` give at most the value of `b`.
private lemma expectedBest_one_le {r : Fin (K + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr : ∑ k, r k = 1)
    {v : Fin (K + 1) → ℝ} (hv : Monotone v) {b : Fin (K + 1)} (hb : ∀ k, b < k → r k = 0)
    (n : ℕ) : expectedBest (fun _ : Unit => r) v (fun _ => n) ≤ v b := by
  rw [expectedBest_one r hr]
  have key : ∀ k : Fin K, (v k.succ - v k.castSucc) * (1 - cdf r k.castSucc ^ n) ≤
      (if k.castSucc < b then v k.succ - v k.castSucc else 0) := by
    intro k
    have hΔ : 0 ≤ v k.succ - v k.castSucc := step_nonneg hv k
    by_cases hk : k.castSucc < b
    · simp only [hk, ↓reduceIte]
      have := pow_nonneg (cdf_nonneg hr0 k.castSucc) n
      nlinarith
    · rw [cdf_eq_one hr fun j hj => hb j (lt_of_le_of_lt (not_lt.1 hk) hj)]
      simp [hk]
  have h := sum_le_sum fun k (_ : k ∈ univ) => key k
  rw [sum_castSucc_lt] at h
  linarith

-- Draws from a law with no weight above the level `t + 1` give at most the value of `t + 1` minus
-- the step below it times `(1 - r (t + 1)) ^ n`.
private lemma expectedBest_one_le_top {r : Fin (K + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hr : ∑ k, r k = 1) {v : Fin (K + 1) → ℝ} (hv : Monotone v) {t : Fin K}
    (hb : ∀ k, t.succ < k → r k = 0) (n : ℕ) :
    expectedBest (fun _ : Unit => r) v (fun _ => n) ≤
      v t.succ - (v t.succ - v t.castSucc) * (1 - r t.succ) ^ n := by
  rw [expectedBest_one r hr]
  have key : ∀ k : Fin K, (v k.succ - v k.castSucc) * (1 - cdf r k.castSucc ^ n) ≤
      (if k.castSucc < t.succ then v k.succ - v k.castSucc else 0) -
        (if k = t then (v t.succ - v t.castSucc) * (1 - r t.succ) ^ n else 0) := by
    intro k
    have hΔ : 0 ≤ v k.succ - v k.castSucc := step_nonneg hv k
    by_cases hkt : k = t
    · subst hkt
      simp only [show k.castSucc < k.succ from Fin.castSucc_lt_succ, ↓reduceIte,
        cdf_castSucc_eq hr hb]
      ring_nf
      exact le_refl _
    · simp only [hkt, ↓reduceIte, sub_zero]
      by_cases hk : k.castSucc < t.succ
      · simp only [hk, ↓reduceIte]
        have := pow_nonneg (cdf_nonneg hr0 k.castSucc) n
        nlinarith
      · rw [cdf_eq_one hr fun j hj => hb j (lt_of_le_of_lt (not_lt.1 hk) hj)]
        simp [hk]
  have h := sum_le_sum fun k (_ : k ∈ univ) => key k
  rw [sum_sub_distrib, sum_castSucc_lt, sum_ite_eq'] at h
  simp only [mem_univ, ite_true] at h
  linarith

/-- **For probability laws $q$ and $r$ and nondecreasing values, $n$ draws from $q$ have a larger
expected largest value than $n$ draws from $r$ for every large $n$ if $q$ can reach a higher value
than $r$, and also if $q$ gives more weight than $r$ to a level above which $r$ has no weight and
whose value is larger than that of the level below it.** Let $q$ and $r$ be probability laws on the
levels $0, 1, \dots, K$ and let $v_0 \le v_1 \le \dots \le v_K$ be the values of the levels. Let
$M_q(n)$ and $M_r(n)$ be the expected largest value among $n$ independent draws from $q$ and from
$r$, and $v_0$ for $n = 0$. In each of the following two cases there is $n_0$ with $M_r(n) < M_q(n)$
for every $n \ge n_0$:

1. $q(a) > 0$, $r(k) = 0$ for every $k > b$, and $v_b < v_a$, for two levels $a$ and $b$;
2. $r(k) = 0$ for every $k > t$, $r(t) < q(t)$ and $v_{t-1} < v_t$, for a level $t \ge 1$.

Source: derived here. Background: V. A. Cicirello and S. F. Smith, *The Max K-Armed Bandit: A New
Model of Exploration Applied to Search Heuristic Selection*, AAAI 2005 (not read; unverified). -/
theorem eventually_lt {q r : Fin (K + 1) → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hr0 : ∀ k, 0 ≤ r k) (hr : ∑ k, r k = 1) {v : Fin (K + 1) → ℝ} (hv : Monotone v) :
    (∀ a b : Fin (K + 1), 0 < q a → (∀ k, b < k → r k = 0) → v b < v a →
      ∀ᶠ n in atTop, expectedBest (fun _ : Unit => r) v (fun _ => n) <
        expectedBest (fun _ : Unit => q) v (fun _ => n)) ∧
    (∀ t : Fin K, (∀ k, t.succ < k → r k = 0) → r t.succ < q t.succ →
      v t.castSucc < v t.succ →
      ∀ᶠ n in atTop, expectedBest (fun _ : Unit => r) v (fun _ => n) <
        expectedBest (fun _ : Unit => q) v (fun _ => n)) := by
  have hq1 : ∀ a, q a ≤ 1 := fun a =>
    hq ▸ single_le_sum (f := q) (fun k _ => hq0 k) (mem_univ a)
  refine ⟨fun a b ha hb hlt => ?_, fun t hb hlt hstep => ?_⟩
  · have hx0 : 0 ≤ 1 - q a := by linarith [hq1 a]
    have hx1 : 1 - q a < 1 := by linarith
    have ht : Tendsto (fun n : ℕ => (v a - v 0) * (1 - q a) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul (v a - v 0)
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.2 hlt))] with n hn
    have h1 := le_expectedBest_one hq0 hq hv a n
    have h2 := expectedBest_one_le hr0 hr hv hb n
    linarith
  · set x := 1 - q t.succ with hx
    set y := 1 - r t.succ with hy
    have hx0 : 0 ≤ x := by linarith [hq1 t.succ]
    have hxy : x < y := by linarith
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
    have hr0' : 0 ≤ x / y := div_nonneg hx0 hy0.le
    have hr1 : x / y < 1 := (div_lt_one hy0).2 hxy
    have ht : Tendsto (fun n : ℕ => (v t.succ - v 0) * (x / y) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0' hr1).const_mul (v t.succ - v 0)
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.2 hstep))] with n hn
    have h1 := le_expectedBest_one hq0 hq hv t.succ n
    have h2 := expectedBest_one_le_top hr0 hr hv hb n
    have hyn : 0 < y ^ n := pow_pos hy0 n
    have h3 : (v t.succ - v 0) * x ^ n < (v t.succ - v t.castSucc) * y ^ n := by
      have : (v t.succ - v 0) * x ^ n = (v t.succ - v 0) * (x / y) ^ n * y ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ hyn.ne']
      rw [this]
      exact mul_lt_mul_of_pos_right hn hyn
    rw [← hx] at h1
    rw [← hy] at h2
    linarith

end MathlibExt.Probability.MaximumOfDrawsFromSeveralLaws
