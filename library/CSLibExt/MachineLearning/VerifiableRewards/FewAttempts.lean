/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import MathlibExt.Probability.Statistics.Sufficiency.BinomialCompleteness

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Convex.Integral

/-!
# What n attempts per problem can and cannot tell

Each problem of a test gets $n$ attempts. Which quantities can be estimated without bias from them,
however many problems there are? In particular, when can the mean pass@k, the chance that at least
one of $k$ attempts succeeds, be estimated?

**Setting.** Each attempt at a problem succeeds independently with the success probability
$p \in [0, 1]$ of the problem, and every problem gets the same number $n$ of attempts. An estimate
is a real function of all the outcomes, and it is unbiased for $g(p)$ when its mean is $g(p)$ for
every $p \in [0, 1]$. For a test, the success probability of each problem is drawn afresh for every
problem from a law $\nu$ on $[0, 1]$, independently for the problems, and the mean pass@k is
$\int (1 - (1 - p)^k) \, d\nu(p)$.

* `trialWeight`, `attemptMean`, `countEstimate`: the probability of the outcomes, the mean of an
  estimate, and the estimate $\sum_{j \le n} a_j \binom{s}{j} / \binom{n}{j}$ of a polynomial
  $\sum_j a_j p^j$ from the number $s$ of successes.
* `unbiased_iff_polynomial`: for $n$ attempts, $g$ has an unbiased estimate exactly when it agrees
  on $[0, 1]$ with a polynomial of degree at most $n$; the estimate from the number of successes is
  then unique on $0, \dots, n$.
* `pass_at_k`: for $n$ attempts and $k \ge 0$, pass@k has an unbiased estimate exactly when
  $k \le n$, and for $k \le n$ the only one that depends on the number $s$ of successes is
  $1 - \binom{n - s}{k} / \binom{n}{k}$.
* `best_of_two`: $\max(p, 1/2)$ has no unbiased estimate from any fixed number of attempts, and
  $\max(p, q)$ none from fixed numbers of attempts at two problems.
* `outcomeProb`, `problemsMean`, `meanPassAtK`: the probability of the outcomes, the mean of an
  estimate from $m$ problems and the mean pass@k, when the success probability is drawn from a
  probability law $\nu$ (weights and integrals for a finite measure).
* `moments_decide`: for $n$ attempts per problem, two finite measures with the same moments up to
  $n$ give the same weights to the outcomes of any number of problems.
* `gridPoint`, `evenLaw`, `oddLaw`, `two_laws`: for every $n$, two probability laws on the points
  $j/(n + 1)$ give the same probabilities to the outcomes of $n$ attempts at each of any number of
  problems, but different mean pass@k for every $k > n$; so for $k > n$ no function of these
  outcomes is unbiased for the mean pass@k under every law.
* `one_attempt`: for one attempt per problem and $k \ge 1$, the outcomes depend only on the mean
  success probability $a$, and the mean pass@k can be every value between $a$ and $1 - (1 - a)^k$,
  and no other.

**Reading.** For one problem with $n$ independent attempts, exactly the functions that agree on
$[0, 1]$ with a polynomial of degree at most $n$ in the success probability have unbiased estimates.
So pass@k has one for $k \le n$ only, and the value of the better of two answers, $\max(p, q)$, has
none from fixed numbers of attempts. Suppose that the success probability of each problem is drawn
independently from the same unknown law, with no restriction on the law, and that only the outcomes
of $n$ attempts per problem are observed. Then for $k > n$ no finite number of problems gives an
estimate that is unbiased for the mean pass@k under every law, and in general even the probabilities
of the outcomes do not determine this mean. With one attempt per problem, $k \ge 1$ and a given mean
success probability $a$, the mean pass@k can be every number between $a$ and $1 - (1 - a)^k$; this
is a statement on the law, not a confidence interval computed from a test. For $n = 0$ the attempts
say nothing at all: only constants have unbiased estimates.

**Not claimed:** the sharp bounds for two or more attempts per problem; biased estimates with small
error; a random number of attempts per problem; assumptions on the law of the success probability.

## References

* [M. Chen et al., *Evaluating large language models trained on code*][chen2021evaluating] (not
  read; unverified)
* E. L. Lehmann and H. Scheffé, *Completeness, similar regions, and unbiased estimation. Part I*,
  Sankhyā 10 (1950), 305–340 (not read; unverified)
* Casella–Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, Theorem 7.3.23 (not read;
  unverified).
* Lehmann, E. L. and Casella, G., *Theory of Point Estimation*, 2nd edition (Springer Texts in
  Statistics, Springer, 1998), Chapter 1 (not read; unverified).
* R. Vandermeulen and C. Scott, *An Operator Theoretic Approach to Nonparametric Mixture Models*,
  [Theorems 4.2 and 4.4, pp. 5–6, and Lemma 6.5, p. 14](https://arxiv.org/pdf/1607.00071v2#page=14)
  (not read; unverified).
* Y. Rabani, L. Schulman and C. Swamy, [*Learning Mixtures of Arbitrary Distributions over Large
  Discrete Domains*, ITCS 2014, Theorems 6.1(i) and 6.2, pp. 22–24, especially
  (7)](https://arxiv.org/pdf/1212.1527v3#page=23) (not read; unverified).
* W. Kong and G. Valiant, [*Spectrum Estimation from Samples*, §4.2, Lemma 2 and the construction
  immediately following it, p. 19](https://arxiv.org/pdf/1602.00061v5#page=19) (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.FewAttempts

open MeasureTheory ProbabilityTheory Finset Polynomial
open scoped unitInterval

/-- **The probability of the outcomes of the attempts.** For a real number $p$ and outcomes
$x \in \{0, 1\}^n$ of $n$ attempts, the product $\prod_i p^{x_i}(1 - p)^{1 - x_i}$: for
$p \in [0, 1]$, the probability of $x$ when each attempt succeeds independently with probability
$p$.

Source: introduced here. -/
def trialWeight {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then p else 1 - p

/-- **The mean of an estimate from $n$ attempts.** For a real number $p$ and a real function $h$ of
the outcomes $x \in \{0, 1\}^n$, the sum $\sum_x \prod_i p^{x_i}(1 - p)^{1 - x_i} h(x)$: for
$p \in [0, 1]$, the mean of $h$ when each attempt succeeds independently with probability $p$.

Source: introduced here. -/
def attemptMean (n : ℕ) (p : ℝ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, trialWeight p x * h x

/-- **The estimate of a polynomial from the number of successes.** For a polynomial
$P = \sum_j a_j X^j$ and a number $n$ of attempts, the function
$T(s) = \sum_{j = 0}^{n} a_j \binom{s}{j} / \binom{n}{j}$ of the number $s$ of successes.

Source: introduced here. -/
noncomputable def countEstimate (n : ℕ) (P : ℝ[X]) (s : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), P.coeff j * (s.choose j : ℝ) / n.choose j

-- The polynomial whose value at `p` is the probability of the outcomes `x`.
private noncomputable def weightPoly {n : ℕ} (x : Fin n → Bool) : ℝ[X] :=
  ∏ i, if x i then X else 1 - X

private theorem eval_weightPoly {n : ℕ} (x : Fin n → Bool) (p : ℝ) :
    (weightPoly x).eval p = trialWeight p x := by
  simp only [weightPoly, trialWeight, eval_prod]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

private theorem natDegree_weightPoly {n : ℕ} (x : Fin n → Bool) : (weightPoly x).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ (univ : Finset (Fin n)),
      (if x i then (X : ℝ[X]) else 1 - X).natDegree ≤ 1 := fun i _ => by
    split_ifs
    · exact natDegree_X_le
    · exact (natDegree_sub_le _ _).trans (by simp)
  calc ∑ i, (if x i then (X : ℝ[X]) else 1 - X).natDegree ≤ ∑ _i : Fin n, 1 := sum_le_sum h
    _ = n := by simp

-- The mean of an estimate is the value of a polynomial of degree at most `n`.
private theorem attemptMean_eq_eval (n : ℕ) (h : (Fin n → Bool) → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ p : ℝ, attemptMean n p h = P.eval p := by
  refine ⟨∑ x, C (h x) * weightPoly x, natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_weightPoly x), fun p => ?_⟩
  simp only [attemptMean, eval_finsetSum, eval_mul, eval_C, eval_weightPoly]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

-- The estimate that is `1` when the first `j` attempts all succeed.
private def firstSucceed (n j : ℕ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if (i : ℕ) < j then (if x i then 1 else 0) else 1

private theorem attemptMean_firstSucceed {n j : ℕ} (hj : j ≤ n) (p : ℝ) :
    attemptMean n p (firstSucceed n j) = p ^ j := by
  classical
  have h := Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if b then p else 1 - p) * (if (i : ℕ) < j then (if b then 1 else 0) else 1))
  simp only [attemptMean, trialWeight, firstSucceed, ← Finset.prod_mul_distrib]
  rw [← h]
  have hi : ∀ i : Fin n, ∑ b : Bool, (if b then p else 1 - p) *
      (if (i : ℕ) < j then (if b then 1 else 0) else 1) = if (i : ℕ) < j then p else 1 := by
    intro i
    by_cases hij : (i : ℕ) < j <;> simp [hij]
  simp only [hi]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Fin.card_filter_val_lt, min_eq_right hj]

-- An estimate whose mean is a given polynomial of degree at most `n`.
private theorem exists_attemptMean_eq (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    ∃ h : (Fin n → Bool) → ℝ, ∀ p : ℝ, attemptMean n p h = P.eval p := by
  refine ⟨fun x => ∑ j ∈ range (n + 1), P.coeff j * firstSucceed n j x, fun p => ?_⟩
  have hlin : attemptMean n p (fun x => ∑ j ∈ range (n + 1), P.coeff j * firstSucceed n j x) =
      ∑ j ∈ range (n + 1), P.coeff j * attemptMean n p (firstSucceed n j) := by
    simp only [attemptMean, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hlin, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  exact Finset.sum_congr rfl fun j hj =>
    by rw [attemptMean_firstSucceed (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

-- Two functions of the number of successes with the same mean for every success probability
-- agree on `0, …, n`.
private theorem count_unique {n : ℕ} {T T' : ℕ → ℝ}
    (h : ∀ p : I, ∫ c, T c ∂Bin(n, p) = ∫ c, T' c ∂Bin(n, p)) : ∀ s ≤ n, T s = T' s := by
  have hc := MathlibExt.Probability.Statistics.Sufficiency.isCompleteStatistic_binomial_count
    n (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hae := hc.ae_eq_of_integral_eq (g := T) (h := T') (measurable_of_countable _)
    (measurable_of_countable _) (fun _ => integrable_binomial _) (fun _ => integrable_binomial _)
    (fun θ => h _) ⟨1 / 2, by norm_num, by norm_num⟩
  intro s hs
  by_contra hne
  have hnull := ae_iff.1 hae
  have hsub : ({s} : Set ℕ) ⊆ {c | ¬T (id c) = T' (id c)} := by
    intro c hc'
    rw [Set.mem_singleton_iff.1 hc']
    exact hne
  have h0 : Bin(n, ⟨1 / 2, by norm_num, by norm_num⟩) {s} = 0 := measure_mono_null hsub hnull
  have hreal := binomial_real_singleton n s ⟨1 / 2, by norm_num, by norm_num⟩
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal
  have hpos : (0 : ℝ) < (n.choose s) * (1 / 2) ^ s * (1 - 1 / 2) ^ (n - s) := by
    have := Nat.choose_pos hs
    positivity
  linarith

/-- **For $n$ attempts at a problem, each succeeding independently with probability $p$, a real
function $g$ has an estimate whose mean is $g(p)$ for every $p \in [0, 1]$ exactly when $g$ agrees
on $[0, 1]$ with a polynomial of degree at most $n$; for such a polynomial $\sum_j a_j X^j$ the
function $T(s) = \sum_{j \le n} a_j \binom{s}{j} / \binom{n}{j}$ of the number $s$ of successes is
such an estimate, and it is the only one that depends on the number of successes alone, on
$s = 0, \dots, n$.** Each of $n$ attempts at a problem succeeds independently with probability
$p \in [0, 1]$. An estimate is a real function $h$ of the outcomes $x \in \{0, 1\}^n$; its mean is
$\mathbb{E}_p h = \sum_x \prod_{i} p^{x_i} (1 - p)^{1 - x_i} \, h(x)$, and the number of successes
$c$ has the binomial law $\operatorname{Bin}(n, p)$.

1. Some $h$ has $\mathbb{E}_p h = g(p)$ for every $p \in [0, 1]$ if and only if some polynomial $P$
   of degree at most $n$ has $g(p) = P(p)$ for every $p \in [0, 1]$.
2. For a polynomial $P = \sum_j a_j X^j$ of degree at most $n$ and
   $T(s) = \sum_{j = 0}^{n} a_j \binom{s}{j} / \binom{n}{j}$, $\mathbb{E}\, T(c) = P(p)$ for every
   $p \in [0, 1]$.
3. Every real function $T'$ of the number of successes with $\mathbb{E}\, T'(c) = P(p)$ for every
   $p \in [0, 1]$ has $T'(s) = T(s)$ for $s = 0, \dots, n$.

Source: item 1 is the classical description of the functions of a binomial parameter that have
unbiased estimates, as in Lehmann, E. L. and Casella, G., *Theory of Point Estimation*, 2nd edition
(Springer Texts in Statistics, Springer, 1998), Chapter 2 (not read; unverified); the uniqueness in
item 3 is a case of the uniqueness of functions of a complete statistic with the same means,
Lehmann–Scheffé (1950); Casella–Berger, 2nd ed., proof of Theorem 7.3.23 (not read; unverified), for
the number of successes, whose completeness is proved in the library (the completeness of the
binomial count is treated in Lehmann, E. L. and Casella, G., *Theory of Point Estimation*, 2nd
edition (Springer Texts in Statistics, Springer, 1998), Chapter 1 (not read; unverified)). Derived
here, with its proof: item 2 in this form. -/
theorem unbiased_iff_polynomial (n : ℕ) (g : ℝ → ℝ) :
    ((∃ h : (Fin n → Bool) → ℝ, ∀ p : I, attemptMean n p h = g p) ↔
      ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ p : I, g p = P.eval (p : ℝ)) ∧
    ∀ P : ℝ[X], P.natDegree ≤ n →
      (∀ p : I, ∫ c, countEstimate n P c ∂Bin(n, p) = P.eval (p : ℝ)) ∧
      ∀ T : ℕ → ℝ, (∀ p : I, ∫ c, T c ∂Bin(n, p) = P.eval (p : ℝ)) →
        ∀ s ≤ n, T s = countEstimate n P s := by
  have hcount : ∀ P : ℝ[X], P.natDegree ≤ n →
      ∀ p : I, ∫ c, countEstimate n P c ∂Bin(n, p) = P.eval (p : ℝ) := by
    intro P hP p
    have hj : ∀ j ∈ range (n + 1), (n.choose j : ℝ) ≠ 0 := fun j hj => by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).ne'
    simp only [countEstimate]
    rw [integral_finsetSum _ fun j _ => integrable_binomial _,
      eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    refine Finset.sum_congr rfl fun j hj' => ?_
    simp only [mul_div_assoc]
    rw [integral_const_mul, integral_div, integral_choose_binomial,
      mul_div_cancel_left₀ _ (hj j hj')]
  refine ⟨⟨fun ⟨h, hh⟩ => ?_, fun ⟨P, hP, hg⟩ => ?_⟩, fun P hP => ⟨hcount P hP, fun T hT => ?_⟩⟩
  · obtain ⟨P, hP, hPe⟩ := attemptMean_eq_eval n h
    exact ⟨P, hP, fun p => by rw [← hh p, hPe]⟩
  · obtain ⟨h, hh⟩ := exists_attemptMean_eq n P hP
    exact ⟨h, fun p => by rw [hh, hg]⟩
  · exact count_unique fun p => by rw [hT p, hcount P hP p]

-- A polynomial that agrees with another on the unit interval is that polynomial.
private theorem eq_of_eval_eq_on_I {P Q : ℝ[X]} (h : ∀ p : I, P.eval (p : ℝ) = Q.eval (p : ℝ)) :
    P = Q := by
  refine eq_of_infinite_eval_eq P Q (Set.Infinite.mono (fun x hx => ?_) (Set.Icc_infinite
    (zero_lt_one' ℝ)))
  exact h ⟨x, hx⟩

-- The polynomial of pass@k.
private theorem eval_passPoly (k : ℕ) (p : ℝ) :
    ((1 : ℝ[X]) - (1 - X) ^ k).eval p = passAtK k p := by
  simp [passAtK]

private theorem natDegree_passPoly {k : ℕ} (hk : 1 ≤ k) :
    ((1 : ℝ[X]) - (1 - X) ^ k).natDegree = k := by
  have h1 : ((1 : ℝ[X]) - X).natDegree = 1 := by
    rw [show (1 : ℝ[X]) - X = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
  have h2 : (((1 : ℝ[X]) - X) ^ k).natDegree = k := by
    rw [natDegree_pow, h1, mul_one]
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [h2, natDegree_one]; omega), h2]

/-- **For $n$ attempts at a problem, each succeeding independently with probability $p$, and an
integer $k \ge 0$, the pass@k value $1 - (1 - p)^k$ has an estimate whose mean is this value for
every $p \in [0, 1]$ exactly when $k \le n$; for $k \le n$ the only function of the number $s$ of
successes with this mean, on $s = 0, \dots, n$, is $1 - \binom{n - s}{k} / \binom{n}{k}$.** Each of
$n$ attempts at a problem succeeds independently with probability $p \in [0, 1]$. An estimate is a
real function $h$ of the outcomes $x \in \{0, 1\}^n$; its mean is
$\mathbb{E}_p h = \sum_x \prod_{i} p^{x_i} (1 - p)^{1 - x_i} \, h(x)$, and the number of successes
$c$ has the binomial law $\operatorname{Bin}(n, p)$. Write $\mathrm{pass@}k(p) = 1 - (1 - p)^k$.

1. Some $h$ has $\mathbb{E}_p h = \mathrm{pass@}k(p)$ for every $p \in [0, 1]$ if and only if
   $k \le n$.
2. If $k \le n$, a real function $T$ of the number of successes has
   $\mathbb{E}\, T(c) = \mathrm{pass@}k(p)$ for every $p \in [0, 1]$ if and only if
   $T(s) = 1 - \binom{n - s}{k} / \binom{n}{k}$ for $s = 0, \dots, n$.

Source: derived here, except the following. Item 1 is a case of the classical description of the
functions of a binomial parameter that have unbiased estimates, as in Lehmann, E. L. and Casella,
G., *Theory of Point Estimation*, 2nd edition (Springer Texts in Statistics, Springer, 1998),
Chapter 2 (not read; unverified), since $1 - (1 - p)^k$ is a polynomial of degree $k$ in $p$. In
item 2 the mean of $1 - \binom{n - c}{k} / \binom{n}{k}$ is [M. Chen et al., *Evaluating large
language models trained on code*, arXiv:2107.03374, 2021, Section 2.1 (not read;
unverified)][chen2021evaluating], which states that the estimator is unbiased, for $1 \le k \le n$,
and the uniqueness in item 2 is a case of the uniqueness of functions of a complete statistic with
the same means, Lehmann–Scheffé (1950); Casella–Berger, 2nd ed., proof of Theorem 7.3.23 (not read;
unverified), for the number of successes, whose completeness is proved in the library (the
completeness of the binomial count is treated in Lehmann, E. L. and Casella, G., *Theory of Point
Estimation*, 2nd edition (Springer Texts in Statistics, Springer, 1998), Chapter 1 (not read;
unverified)). -/
theorem pass_at_k (n k : ℕ) :
    ((∃ h : (Fin n → Bool) → ℝ, ∀ p : I, attemptMean n p h = passAtK k p) ↔ k ≤ n) ∧
    (k ≤ n → ∀ T : ℕ → ℝ, (∀ p : I, ∫ c, T c ∂Bin(n, p) = passAtK k p) ↔
      ∀ s ≤ n, T s = passAtKEstimator n k s) := by
  refine ⟨?_, fun hk T => ⟨fun hT => count_unique fun p => by
    rw [hT p, integral_passAtKEstimator hk p], fun hT => fun p => ?_⟩⟩
  · rw [(unbiased_iff_polynomial n _).1]
    constructor
    · rintro ⟨P, hP, hg⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Nat.zero_le n
      · have hPQ : P = 1 - (1 - X) ^ k := eq_of_eval_eq_on_I fun p => by
          rw [← hg p, eval_passPoly]
        rw [← natDegree_passPoly hk, ← hPQ]
        exact hP
    · intro hk
      refine ⟨1 - (1 - X) ^ k, ?_, fun p => (eval_passPoly k p).symm⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · rw [natDegree_passPoly hk1]
        exact hk
  · rw [← integral_passAtKEstimator hk p, integral_binomial, integral_binomial]
    exact Finset.sum_congr rfl fun s hs => by rw [hT s (Finset.mem_Iic.1 hs)]

-- No estimate from `n` attempts has the mean `max p (1/2)` for every success probability `p`.
private theorem no_estimate_max_half (n : ℕ) :
    ¬∃ h : (Fin n → Bool) → ℝ, ∀ p : I, attemptMean n p h = max (p : ℝ) (1 / 2) := by
  intro hex
  obtain ⟨P, -, hP⟩ := (unbiased_iff_polynomial n (fun p => max p (1 / 2))).1.1 hex
  have hC : P = C (1 / 2) := eq_of_infinite_eval_eq P (C (1 / 2)) <| Set.Infinite.mono
    (fun x hx => by
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
      have h := hP ⟨x, hx'⟩
      simp only at h
      simp only [Set.mem_ofPred_eq, eval_C]
      rw [← h, max_eq_right hx.2])
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2))
  have h1 := hP 1
  rw [hC, eval_C] at h1
  norm_num at h1

/-- **For independent attempts, no estimate from a fixed number $n$ of attempts at a problem has the
mean $\max(p, 1/2)$ for every success probability $p \in [0, 1]$, and no estimate from $n_1$
attempts at one problem and $n_2$ attempts at another has the mean $\max(p, q)$ for all success
probabilities $p, q \in [0, 1]$ of the two problems.** Every attempt succeeds independently with the
success probability of its problem, and an estimate is a real function of all the outcomes.

1. No real function $h$ of $x \in \{0, 1\}^n$ has
   $\sum_x \prod_i p^{x_i}(1 - p)^{1 - x_i} h(x) = \max(p, 1/2)$ for every $p \in [0, 1]$.
2. No real function $h$ of $x \in \{0, 1\}^{n_1}$ and $y \in \{0, 1\}^{n_2}$ has a mean equal to
   $\max(p, q)$ for all $p, q \in [0, 1]$, the mean being $\sum_{x, y} w_p(x) w_q(y) h(x, y)$ with
   $w_p(x) = \prod_i p^{x_i}(1 - p)^{1 - x_i}$.

Source: derived here, except that item 1 follows from the classical description of the functions of
a binomial parameter that have unbiased estimates, as in Lehmann, E. L. and Casella, G., *Theory of
Point Estimation*, 2nd edition (Springer Texts in Statistics, Springer, 1998), Chapter 2 (not read;
unverified), since $\max(p, 1/2)$ agrees with no polynomial on $[0, 1]$. -/
theorem best_of_two (n n₁ n₂ : ℕ) :
    (¬∃ h : (Fin n → Bool) → ℝ, ∀ p : I, attemptMean n p h = max (p : ℝ) (1 / 2)) ∧
    ¬∃ h : (Fin n₁ → Bool) → (Fin n₂ → Bool) → ℝ, ∀ p q : I,
      ∑ x, ∑ y, trialWeight (p : ℝ) x * trialWeight (q : ℝ) y * h x y = max (p : ℝ) q := by
  refine ⟨no_estimate_max_half n, fun ⟨h, hh⟩ => no_estimate_max_half n₁ ⟨fun x =>
    ∑ y, trialWeight (1 / 2 : ℝ) y * h x y, fun p => ?_⟩⟩
  have hq := hh p ⟨1 / 2, by norm_num, by norm_num⟩
  simp only at hq
  rw [← hq]
  simp only [attemptMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **The weight of the outcomes of $n$ attempts when the success probability is drawn from a
measure.** For a measure $\nu$ on $[0, 1]$ and outcomes $x \in \{0, 1\}^n$, the integral $\int
\prod_i p^{x_i}(1 - p)^{1 - x_i} \, d\nu(p)$, read as $0$ when the function is not integrable, which
can happen only when $\nu$ is not finite: for a probability law $\nu$, the probability of $x$ when
the success probability $p$ of the problem is drawn from $\nu$ and the attempts then succeed
independently with probability $p$.

Source: introduced here. -/
noncomputable def outcomeProb {n : ℕ} (ν : Measure I) (x : Fin n → Bool) : ℝ :=
  ∫ p, trialWeight (p : ℝ) x ∂ν

/-- **The weighted sum of an estimate from $m$ problems.** For a measure $\nu$ on $[0, 1]$
and a real function $H$ of the outcomes $X_{il}$ of $n$ attempts at each of $m$ problems, the sum
over all $X$ of $H(X)$ times the product over the problems of the weights
$\int \prod_l p^{X_{il}}(1 - p)^{1 - X_{il}} \, d\nu(p)$, each read as $0$ when the function is not
integrable, which can happen only when $\nu$ is not finite: for a probability law $\nu$, the mean of
$H$ when the success probability of each problem is drawn afresh from $\nu$, independently for the
problems.

Source: introduced here. -/
noncomputable def problemsMean (n m : ℕ) (ν : Measure I) (H : (Fin m → Fin n → Bool) → ℝ) :
    ℝ :=
  ∑ X, (∏ i, outcomeProb ν (X i)) * H X

/-- **The integral of pass@k against a measure.** For a measure $\nu$ on $[0, 1]$ and an
integer $k \ge 0$, the integral $\int (1 - (1 - p)^k) \, d\nu(p)$, read as $0$ when the function is
not integrable, which can happen only when $\nu$ is not finite: for a probability law $\nu$ of the
success probability, the mean pass@k.

Source: introduced here. -/
noncomputable def meanPassAtK (ν : Measure I) (k : ℕ) : ℝ :=
  ∫ p, passAtK k p ∂ν

-- Powers of the success probability are integrable for a finite measure.
private theorem integrable_pow_coe (ν : Measure I) [IsFiniteMeasure ν] (j : ℕ) :
    Integrable (fun p : I => (p : ℝ) ^ j) ν :=
  Integrable.of_bound ((measurable_subtype_coe.pow_const j).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg p.2.1]
      exact pow_le_one₀ p.2.1 p.2.2)

-- The integral of a polynomial of degree at most `n` in terms of the moments up to `n`.
private theorem integral_eval_eq (ν : Measure I) [IsFiniteMeasure ν] {n : ℕ} (P : ℝ[X])
    (hP : P.natDegree ≤ n) :
    ∫ p, P.eval (p : ℝ) ∂ν = ∑ j ∈ range (n + 1), P.coeff j * ∫ p, (p : ℝ) ^ j ∂ν := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  rw [integral_finsetSum _ fun j _ => (integrable_pow_coe ν j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **For two finite measures $\nu, \nu'$ on $[0, 1]$ with the same moments $\int p^j$ for
$j = 0, \dots, n$, the integrated weights of every outcome of $n$ attempts at a problem agree, and
so do the weighted sums of every real function of the outcomes of $n$ attempts at each of any number
of problems.** Let $\int p^j \, d\nu = \int p^j \, d\nu'$ for $j = 0, \dots, n$.

1. For every $x \in \{0, 1\}^n$,
   $\int \prod_i p^{x_i}(1 - p)^{1 - x_i} \, d\nu = \int \prod_i p^{x_i}(1 - p)^{1 - x_i} \, d\nu'$.
2. For every $m$ and every real function $H$ of the outcomes $X_{il}$ of $n$ attempts at each of $m$
   problems, $\sum_X H(X) \prod_{i} \int \prod_l p^{X_{il}}(1 - p)^{1 - X_{il}} \, d\nu(p)$ is the
   same for $\nu$ and $\nu'$.

For probability laws these are the probabilities of the outcomes and the means of $H$ when the
success probability of each problem is drawn afresh from the law, independently for the problems,
and the attempts are independent given it.

Source: derived here. -/
theorem moments_decide (n : ℕ) (ν ν' : Measure I) [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ j ≤ n, ∫ p, (p : ℝ) ^ j ∂ν = ∫ p, (p : ℝ) ^ j ∂ν') :
    (∀ x : Fin n → Bool, outcomeProb ν x = outcomeProb ν' x) ∧
    ∀ (m : ℕ) (H : (Fin m → Fin n → Bool) → ℝ), problemsMean n m ν H = problemsMean n m ν' H := by
  have hx : ∀ x : Fin n → Bool, outcomeProb ν x = outcomeProb ν' x := fun x => by
    simp only [outcomeProb, ← eval_weightPoly]
    rw [integral_eval_eq ν _ (natDegree_weightPoly x),
      integral_eval_eq ν' _ (natDegree_weightPoly x)]
    exact Finset.sum_congr rfl fun j hj => by
      rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  refine ⟨hx, fun m H => ?_⟩
  simp only [problemsMean, hx]

/-- **The points $j/(n + 1)$ of $[0, 1]$.** For integers $n, j \ge 0$, the point $j/(n + 1)$ for
$j \le n + 1$; the definition clips larger $j$ to $1$.

Source: introduced here. -/
noncomputable def gridPoint (n j : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / (n + 1))

/-- **The law on the points $j/(n + 1)$ with even $j$.** The measure on $[0, 1]$ that gives the
point $j/(n + 1)$ the weight $\binom{n+1}{j} (1 + (-1)^j) / 2^{n+1}$ for $j = 0, \dots, n + 1$: the
weight $\binom{n+1}{j}/2^n$ for even $j$ and $0$ for odd $j$.

Source: on the grid $j/(n + 1)$, one of the two laws of the construction of W. Kong and G. Valiant,
[*Spectrum Estimation from Samples*, §4.2, Lemma 2 and the construction immediately following it, p.
19](https://arxiv.org/pdf/1602.00061v5#page=19) (not read; unverified), which splits signed weights
into normalized positive and negative parts; the other is the law with odd $j$. -/
noncomputable def evenLaw (n : ℕ) : Measure I :=
  ∑ j ∈ range (n + 2), ENNReal.ofReal ((n + 1).choose j * (1 + (-1) ^ j) / 2 ^ (n + 1)) •
    Measure.dirac (gridPoint n j)

/-- **The law on the points $j/(n + 1)$ with odd $j$.** The measure on $[0, 1]$ that gives the point
$j/(n + 1)$ the weight $\binom{n+1}{j} (1 - (-1)^j) / 2^{n+1}$ for $j = 0, \dots, n + 1$: the weight
$\binom{n+1}{j}/2^n$ for odd $j$ and $0$ for even $j$.

Source: on the grid $j/(n + 1)$, one of the two laws of the construction of W. Kong and G. Valiant,
[*Spectrum Estimation from Samples*, §4.2, Lemma 2 and the construction immediately following it, p.
19](https://arxiv.org/pdf/1602.00061v5#page=19) (not read; unverified), which splits signed weights
into normalized positive and negative parts; the other is the law with even $j$. -/
noncomputable def oddLaw (n : ℕ) : Measure I :=
  ∑ j ∈ range (n + 2), ENNReal.ofReal ((n + 1).choose j * (1 - (-1) ^ j) / 2 ^ (n + 1)) •
    Measure.dirac (gridPoint n j)

-- The integral against a finite sum of point masses with nonnegative weights.
private theorem integral_sum_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (b : ι → I) (f : I → ℝ) :
    ∫ p, f p ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (b i)) = ∑ i ∈ s, w i * f (b i) := by
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure (by simp)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi), smul_eq_mul]

-- The total mass of a finite sum of point masses with nonnegative weights.
private theorem mass_sum_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (b : ι → I) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (b i)) Set.univ =
      ENNReal.ofReal (∑ i ∈ s, w i) := by
  rw [FunLike.coe_sum, Finset.sum_apply, ENNReal.ofReal_sum_of_nonneg hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

-- The value of a grid point.
private theorem gridPoint_val {n j : ℕ} (hj : j ≤ n + 1) : (gridPoint n j : ℝ) = j / (n + 1) := by
  have h : (j : ℝ) / (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hj⟩
  rw [gridPoint, Set.projIcc_of_mem _ h]

-- The alternating sums of binomial coefficients and powers are Stirling numbers.
private theorem sum_alt_pow (k m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * m.choose i * (i : ℝ) ^ k =
      m.factorial * Nat.stirlingSecond k m := by
  have hf : (fun x : ℕ => (x : ℝ) ^ k) = ∑ j ∈ range (k + 1),
      ((Nat.stirlingSecond k j * j.factorial : ℕ) : ℝ) • (fun x : ℕ => (x.choose j : ℝ)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial x k
    simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast (h.trans (Finset.sum_congr rfl fun j _ => by ring))
  have h1 := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => (x : ℝ) ^ k) m 0
  rw [hf, fwdDiff_iter_finsetSum] at h1
  simp only [fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply,
    fwdDiff_iter_choose_zero] at h1
  have hl : ∑ j ∈ range (k + 1), ((Nat.stirlingSecond k j * j.factorial : ℕ) : ℝ) •
      (if m = j then (1 : ℝ) else 0) = m.factorial * Nat.stirlingSecond k m := by
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hm
    · push_cast; ring
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
  rw [hl] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

-- Stirling numbers of the second kind are positive between `1` and `k`.
private theorem stirlingSecond_pos : ∀ {k m : ℕ}, 1 ≤ m → m ≤ k → 0 < Nat.stirlingSecond k m
  | 0, m, h1, h2 => by omega
  | k + 1, 1, _, _ => by rw [Nat.stirlingSecond_one_right]; norm_num
  | k + 1, m + 2, _, h2 => by
    rw [Nat.stirlingSecond_succ_succ]
    have := stirlingSecond_pos (k := k) (m := m + 1) (by omega) (by omega)
    omega

-- The sums of the binomial coefficients and of the signed binomial coefficients.
private theorem sum_choose_real (m : ℕ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) = 2 ^ m := by
  have h := add_pow (1 : ℝ) 1 m
  simp only [one_pow, one_mul] at h
  rw [← h]
  norm_num

private theorem sum_neg_one_pow_choose {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * m.choose j = 0 := by
  have h := add_pow (-1 : ℝ) 1 m
  simp only [one_pow, mul_one] at h
  rw [← h]
  simp
  omega

-- The signed sum of binomial coefficients and powers.
private theorem sum_neg_one_pow_pow (m k : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * m.choose j * (j : ℝ) ^ k =
      (-1) ^ m * (m.factorial * Nat.stirlingSecond k m) := by
  rw [← sum_alt_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hs : (-1 : ℝ) ^ j = (-1) ^ m * (-1) ^ (m - j) := by
    rw [← pow_add, show m + (m - j) = j + 2 * (m - j) by omega, pow_add, pow_mul]
    norm_num
  rw [hs]
  ring

-- The same sum read from the other end.
private theorem sum_neg_one_pow_reflect (m k : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * m.choose j * ((m : ℝ) - j) ^ k =
      m.factorial * Nat.stirlingSecond k m := by
  rw [← sum_alt_pow, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show m + 1 - 1 - j = m - j by omega, Nat.choose_symm hj', Nat.cast_sub hj']
  ring

-- The weights of the two laws are nonnegative.
private theorem weights_nonneg (n j : ℕ) :
    0 ≤ ((n + 1).choose j : ℝ) * (1 + (-1) ^ j) / 2 ^ (n + 1) ∧
      0 ≤ ((n + 1).choose j : ℝ) * (1 - (-1) ^ j) / 2 ^ (n + 1) := by
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> constructor <;> positivity

/-- **Draw a success probability independently for each problem from a common law and, given it,
make $n$ independent attempts at that problem. For every $n$, the law $\nu_0$ with the probability
$\binom{n+1}{j}/2^n$ at the points $j/(n + 1)$ with even $j$ and the law $\nu_1$ with the same at
odd $j$ give the outcomes of any finite number of independent problems the same probabilities, while
for every $k > n$ the mean pass@k under $\nu_1$ exceeds that under $\nu_0$ by $(n + 1)! \, S(k,
n + 1) / (2^n (n + 1)^k) > 0$, where $S$ denotes the Stirling numbers of the second kind. So for
$k > n$ no function of these outcomes has the mean pass@k as its mean under every probability law of
the success probability.** Let $\nu_0$ give the point $j/(n + 1)$ the probability
$\binom{n+1}{j}/2^n$ for even $j \in \{0, \dots, n + 1\}$ and $\nu_1$ the same for odd $j$. Here the
success probability of each problem is drawn afresh from the law, the attempts then succeed
independently, $\mathrm{pass@}k(p) = 1 - (1 - p)^k$, and $S(k, m)$ is the Stirling number of the
second kind, the number of ways to split a set of $k$ elements into $m$ nonempty parts.

1. $\nu_0$ and $\nu_1$ are probability laws.
2. $\int p^j \, d\nu_0 = \int p^j \, d\nu_1$ for $j = 0, \dots, n$.
3. For every $m$ and every real function $H$ of the outcomes of $n$ attempts at each of $m$
   problems, the mean of $H$ is the same under $\nu_0$ and $\nu_1$.
4. For every $k \ge 0$, the mean pass@k under $\nu_1$ minus the mean pass@k under $\nu_0$ is
   $(n + 1)! \, S(k, n + 1) / (2^n (n + 1)^k)$.
5. For every $k > n$, $\int \mathrm{pass@}k \, d\nu_0 < \int \mathrm{pass@}k \, d\nu_1$.
6. For every $k > n$, no $m$ and no real function $H$ of the outcomes of $n$ attempts at each of $m$
   problems has a mean equal to $\int \mathrm{pass@}k \, d\nu$ for every probability law $\nu$ on
   $[0, 1]$.

Source: derived here, except that for one problem two different probability laws of $p$ that give
the outcomes of $n$ attempts the same probabilities, as in items 1 to 3, are a case of known
constructions of mixtures that $n$ repeated observations cannot tell apart: R. Vandermeulen and C.
Scott, *An Operator Theoretic Approach to Nonparametric Mixture Models*, [Theorems 4.2 and 4.4, pp.
5–6, and Lemma 6.5, p. 14](https://arxiv.org/pdf/1607.00071v2#page=14) (not read; unverified), for
arbitrary distinct grid points and the existence of weights; Y. Rabani, L. Schulman and C. Swamy,
[*Learning Mixtures of Arbitrary Distributions over Large Discrete Domains*, ITCS 2014, Theorems
6.1(i) and 6.2, pp. 22–24, especially (7)](https://arxiv.org/pdf/1212.1527v3#page=23) (not read;
unverified), for the two parities of a scaled equally spaced grid; W. Kong and G. Valiant,
[*Spectrum Estimation from Samples*, §4.2, Lemma 2 and the construction immediately following it, p.
19](https://arxiv.org/pdf/1602.00061v5#page=19) (not read; unverified), for signed weights split
into normalized positive and negative parts, which on the grid $j/(n + 1)$ are the weights used
here. Derived here are any number of problems, the exact difference of the mean pass@k and item 6.
-/
theorem two_laws (n : ℕ) :
    IsProbabilityMeasure (evenLaw n) ∧ IsProbabilityMeasure (oddLaw n) ∧
    (∀ j ≤ n, ∫ p, (p : ℝ) ^ j ∂evenLaw n = ∫ p, (p : ℝ) ^ j ∂oddLaw n) ∧
    (∀ (m : ℕ) (H : (Fin m → Fin n → Bool) → ℝ),
      problemsMean n m (evenLaw n) H = problemsMean n m (oddLaw n) H) ∧
    (∀ k : ℕ, meanPassAtK (oddLaw n) k - meanPassAtK (evenLaw n) k =
      (n + 1).factorial * Nat.stirlingSecond k (n + 1) / (2 ^ n * (n + 1) ^ k)) ∧
    (∀ k : ℕ, n < k → meanPassAtK (evenLaw n) k < meanPassAtK (oddLaw n) k) ∧
    ∀ k : ℕ, n < k → ¬∃ (m : ℕ) (H : (Fin m → Fin n → Bool) → ℝ),
      ∀ ν : Measure I, IsProbabilityMeasure ν → problemsMean n m ν H = meanPassAtK ν k := by
  have hE : ∀ f : I → ℝ, ∫ p, f p ∂evenLaw n = ∑ j ∈ range (n + 2),
      ((n + 1).choose j : ℝ) * (1 + (-1) ^ j) / 2 ^ (n + 1) * f (gridPoint n j) := fun f =>
    integral_sum_dirac _ _ (fun j _ => (weights_nonneg n j).1) _ f
  have hO : ∀ f : I → ℝ, ∫ p, f p ∂oddLaw n = ∑ j ∈ range (n + 2),
      ((n + 1).choose j : ℝ) * (1 - (-1) ^ j) / 2 ^ (n + 1) * f (gridPoint n j) := fun f =>
    integral_sum_dirac _ _ (fun j _ => (weights_nonneg n j).2) _ f
  have hS := sum_choose_real (n + 1)
  have hA := sum_neg_one_pow_choose (m := n + 1) (by omega)
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hEv : IsProbabilityMeasure (evenLaw n) := by
    refine ⟨?_⟩
    rw [evenLaw, mass_sum_dirac _ _ fun j _ => (weights_nonneg n j).1]
    rw [show ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * (1 + (-1) ^ j) / 2 ^ (n + 1) =
        (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) +
          ∑ j ∈ range (n + 2), (-1) ^ j * ((n + 1).choose j : ℝ)) / 2 ^ (n + 1) by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring, hS, hA, add_zero, div_self h2,
      ENNReal.ofReal_one]
  have hOd : IsProbabilityMeasure (oddLaw n) := by
    refine ⟨?_⟩
    rw [oddLaw, mass_sum_dirac _ _ fun j _ => (weights_nonneg n j).2]
    rw [show ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * (1 - (-1) ^ j) / 2 ^ (n + 1) =
        (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) -
          ∑ j ∈ range (n + 2), (-1) ^ j * ((n + 1).choose j : ℝ)) / 2 ^ (n + 1) by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring, hS, hA, sub_zero, div_self h2,
      ENNReal.ofReal_one]
  have hmom : ∀ j ≤ n, ∫ p, (p : ℝ) ^ j ∂evenLaw n = ∫ p, (p : ℝ) ^ j ∂oddLaw n := by
    intro i hi
    rw [hE, hO, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hpt : ∀ j ∈ range (n + 2),
        ((n + 1).choose j : ℝ) * (1 + (-1) ^ j) / 2 ^ (n + 1) * (gridPoint n j : ℝ) ^ i -
          ((n + 1).choose j : ℝ) * (1 - (-1) ^ j) / 2 ^ (n + 1) * (gridPoint n j : ℝ) ^ i =
        2 / (2 ^ (n + 1) * (n + 1) ^ i) * ((-1) ^ j * ((n + 1).choose j : ℝ) * (j : ℝ) ^ i) := by
      intro j hj
      rw [gridPoint_val (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), div_pow]
      field_simp
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_neg_one_pow_pow,
      Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp
  have hprob : ∀ (m : ℕ) (H : (Fin m → Fin n → Bool) → ℝ),
      problemsMean n m (evenLaw n) H = problemsMean n m (oddLaw n) H :=
    (moments_decide n (evenLaw n) (oddLaw n) hmom).2
  have hdiff : ∀ k : ℕ, meanPassAtK (oddLaw n) k - meanPassAtK (evenLaw n) k =
      (n + 1).factorial * Nat.stirlingSecond k (n + 1) / (2 ^ n * (n + 1) ^ k) := by
    intro k
    simp only [meanPassAtK]
    rw [hE, hO, ← Finset.sum_sub_distrib]
    have hpt : ∀ j ∈ range (n + 2),
        ((n + 1).choose j : ℝ) * (1 - (-1) ^ j) / 2 ^ (n + 1) * passAtK k (gridPoint n j) -
          ((n + 1).choose j : ℝ) * (1 + (-1) ^ j) / 2 ^ (n + 1) * passAtK k (gridPoint n j) =
        2 / (2 ^ (n + 1) * (n + 1) ^ k) *
            ((-1) ^ j * ((n + 1).choose j : ℝ) * (((n + 1 : ℕ) : ℝ) - j) ^ k) -
          2 / 2 ^ (n + 1) * ((-1) ^ j * ((n + 1).choose j : ℝ)) := by
      intro j hj
      rw [gridPoint_val (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), passAtK,
        show (1 : ℝ) - j / (n + 1) = ((n + 1 : ℕ) - j) / (n + 1) by push_cast; field_simp,
        div_pow]
      field_simp
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_neg_one_pow_reflect, hA]
    field_simp
    ring
  refine ⟨hEv, hOd, hmom, hprob, hdiff, fun k hk => ?_, fun k hk => ?_⟩
  · have hpos : 0 < Nat.stirlingSecond k (n + 1) := stirlingSecond_pos (by omega) (by omega)
    have := hdiff k
    have hq : (0 : ℝ) < (n + 1).factorial * Nat.stirlingSecond k (n + 1) /
        (2 ^ n * (n + 1) ^ k) := by
      have : (0 : ℝ) < Nat.stirlingSecond k (n + 1) := by exact_mod_cast hpos
      positivity
    linarith
  · rintro ⟨m, H, hH⟩
    have hpos : 0 < Nat.stirlingSecond k (n + 1) := stirlingSecond_pos (by omega) (by omega)
    have h1 := hH (evenLaw n) hEv
    have h2 := hH (oddLaw n) hOd
    have hq : (0 : ℝ) < (n + 1).factorial * Nat.stirlingSecond k (n + 1) /
        (2 ^ n * (n + 1) ^ k) := by
      have : (0 : ℝ) < Nat.stirlingSecond k (n + 1) := by exact_mod_cast hpos
      positivity
    have := hdiff k
    rw [← h1, ← h2, hprob] at this
    linarith

/-- **With one attempt per problem and the success probability drawn from a probability law $\nu$ on
$[0, 1]$ with mean $a$, the success and failure probabilities of a single attempt depend on $\nu$
only through $a$, and for $k \ge 1$ the mean pass@k lies between $a$ and $1 - (1 - a)^k$, each value
of this interval being the mean pass@k of some probability law with mean $a$.** Let $k \ge 1$ and
$\mathrm{pass@}k(p) = 1 - (1 - p)^k$. For a probability law $\nu$ on $[0, 1]$, write $a = \int p \,
d\nu$ and $\mathbb{E}_\nu \mathrm{pass@}k = \int \mathrm{pass@}k \, d\nu$.

1. For every probability law $\nu$, one attempt succeeds with probability $a$ and fails with
   probability $1 - a$, and $a \le \mathbb{E}_\nu \mathrm{pass@}k \le 1 - (1 - a)^k$.
2. For every $a \in [0, 1]$, the law with the probability $a$ at $1$ and $1 - a$ at $0$ (every
   problem solved always or never) has $\mathbb{E}_\nu \mathrm{pass@}k = a$.
3. For every $a \in [0, 1]$, the law with the probability $1$ at $a$ (every problem with the success
   probability $a$) has $\mathbb{E}_\nu \mathrm{pass@}k = 1 - (1 - a)^k$.
4. For every $a \in [0, 1]$ and every $v$ with $a \le v \le 1 - (1 - a)^k$, some probability law
   with mean $a$ has $\mathbb{E}_\nu \mathrm{pass@}k = v$.

Source: derived here. -/
theorem one_attempt {k : ℕ} (hk : 1 ≤ k) :
    (∀ ν : Measure I, IsProbabilityMeasure ν →
      (∀ x : Fin 1 → Bool,
        outcomeProb ν x = if x 0 then ∫ p, (p : ℝ) ∂ν else 1 - ∫ p, (p : ℝ) ∂ν) ∧
      ∫ p, (p : ℝ) ∂ν ≤ meanPassAtK ν k ∧ meanPassAtK ν k ≤ passAtK k (∫ p, (p : ℝ) ∂ν)) ∧
    ∀ a : I,
      meanPassAtK
          (ENNReal.ofReal a • Measure.dirac 1 + ENNReal.ofReal (1 - a) • Measure.dirac 0) k =
        a ∧
      meanPassAtK (Measure.dirac a) k = passAtK k a ∧
      ∀ v : ℝ, (a : ℝ) ≤ v → v ≤ passAtK k a →
        ∃ ν : Measure I, IsProbabilityMeasure ν ∧ ∫ p, (p : ℝ) ∂ν = a ∧ meanPassAtK ν k = v := by
  have hk0 : k ≠ 0 := by omega
  have hP : ∀ p : I, (p : ℝ) ≤ passAtK k p := fun p => by
    have := pow_le_of_le_one (sub_nonneg.2 p.2.2) (sub_le_self _ p.2.1) hk0
    simp only [passAtK]
    linarith
  refine ⟨fun ν hν => ?_, fun a => ?_⟩
  · have hint : Integrable (fun p : I => (p : ℝ)) ν := by simpa using integrable_pow_coe ν 1
    have hint1 : Integrable (fun p : I => 1 - (p : ℝ)) ν := (integrable_const 1).sub hint
    have hintk : Integrable (fun p : I => (1 - (p : ℝ)) ^ k) ν :=
      Integrable.of_bound
        ((measurable_const.sub measurable_subtype_coe).pow_const k).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (sub_nonneg.2 p.2.2)]
          exact pow_le_one₀ (sub_nonneg.2 p.2.2) (sub_le_self _ p.2.1))
    have hpass : meanPassAtK ν k = 1 - ∫ p, (1 - (p : ℝ)) ^ k ∂ν := by
      simp only [meanPassAtK, passAtK]
      rw [integral_sub (integrable_const 1) hintk, integral_const]
      simp
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [outcomeProb, trialWeight, Fin.prod_univ_one]
      by_cases hx : x 0 = true
      · simp [hx]
      · simp only [hx, Bool.false_eq_true, ite_false]
        rw [integral_sub (integrable_const 1) hint, integral_const]
        simp
    · simp only [meanPassAtK]
      exact integral_mono hint ((integrable_const 1).sub hintk) hP
    · have hJ := (convexOn_pow k).map_integral_le (μ := ν) (f := fun p : I => 1 - (p : ℝ))
        (continuous_pow k).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun p => sub_nonneg.2 p.2.2) hint1 hintk
      rw [integral_sub (integrable_const 1) hint, integral_const] at hJ
      simp only [probReal_univ, smul_eq_mul, one_mul] at hJ
      rw [hpass, passAtK]
      linarith
  · have hint : ∀ (c : ℝ) (b : I) (f : I → ℝ),
        Integrable f (ENNReal.ofReal c • Measure.dirac b) := fun c b f =>
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hone : passAtK k ((1 : I) : ℝ) = 1 := by simp [passAtK, hk0]
    have hzero : passAtK k ((0 : I) : ℝ) = 0 := by simp [passAtK]
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    have ha1 : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 a.2.2
    refine ⟨?_, ?_, fun v hv1 hv2 => ?_⟩
    · simp only [meanPassAtK]
      rw [integral_add_measure (hint _ _ _) (hint _ _ _), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha0,
        ENNReal.toReal_ofReal ha1, hone, hzero]
      simp
    · simp only [meanPassAtK]
      rw [integral_dirac]
    · obtain ⟨t, ht0, ht1, htv⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * a + (1 - t) * passAtK k a = v := by
        rcases eq_or_lt_of_le (hP a) with hEq | hlt
        · exact ⟨1, zero_le_one, le_rfl, by linarith⟩
        · refine ⟨(passAtK k a - v) / (passAtK k a - a), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith), ?_⟩
          field_simp
          ring
      set w : Fin 3 → ℝ := ![t * a, t * (1 - a), 1 - t] with hw
      set b : Fin 3 → I := ![1, 0, a] with hb
      have hw0 : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ w i := fun i _ => by
        fin_cases i
        · exact mul_nonneg ht0 ha0
        · exact mul_nonneg ht0 ha1
        · exact sub_nonneg.2 ht1
      refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (b i), ⟨?_⟩, ?_, ?_⟩
      · rw [mass_sum_dirac _ _ hw0, Fin.sum_univ_three]
        simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [show t * a + t * (1 - a) + (1 - t) = 1 by ring, ENNReal.ofReal_one]
      · rw [integral_sum_dirac _ _ hw0, Fin.sum_univ_three]
        simp [hw, hb]
        ring
      · simp only [meanPassAtK]
        rw [integral_sum_dirac _ _ hw0, Fin.sum_univ_three]
        simp only [hw, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hone, hzero]
        rw [← htv]
        ring

end Cslib.MachineLearning.VerifiableRewards.FewAttempts
