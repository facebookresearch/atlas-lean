/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority votes over several questions

A language model answers each prompt several times and the majority answer is kept. Do more votes
help? On one prompt answered right with probability $p$, independently each time, two more votes
help when $1/2 < p < 1$ and hurt when $0 < p < 1/2$. Over many prompts the two effects mix, and the
average accuracy alone does not decide whether voting helps: in the example below it is above one
half, and many votes hurt. This file treats a finite set of questions with weights $m(x)$, each
answered $2k + 1$ times, independently given the question, with the probability $p(x)$ of a right
answer, and the probability $M_k(p) = \sum_{i=k+1}^{2k+1} \binom{2k+1}{i} p^i (1-p)^{2k+1-i}$ that
more than half of the answers are right. Suppose that all the right answers to a question count as
one answer. When all the wrong answers are the same, $M_k$ is the probability that the majority vote
is right.

* For every real $p$, the polynomial difference $M_{k+1}(p)-M_k(p)$ is $(2p - 1) \binom{2k+1}{k}
  (p(1 - p))^{k+1}$. For probabilities, two more votes help when $1/2 < p < 1$, hurt when $0 < p <
  1/2$ and change nothing when $p$ is $0$, $1/2$ or $1$.
* For weights $m(x)$, any real numbers, the gain of the weighted sum $A_k = \sum_x m(x) M_k(p(x))$
  is $\binom{2k+1}{k} \sum_x m(x)(2p(x) - 1)(p(x)(1 - p(x)))^{k+1}$, and three votes beat one
  exactly when $\sum_x m(x) p(x)(1 - p(x))(2p(x) - 1) > 0$.
* For probabilities $p(x) \in [0, 1]$, as the number of votes grows the weighted sum $A_k$ tends to
  $\sum_x m(x) L(p(x))$, with $L = 1$ above one half, $1/2$ at one half and $0$ below: for shares
  of the questions, the share of the questions answered right more than half of the time plus half
  of the share of those answered right half of the time, which need not equal the average accuracy.
  The same result gives the symmetry $M_k(p) + M_k(1 - p) = 1$ and the bound
  $M_k(q) \le q(4q(1 - q))^k$ for $0 \le q \le 1/2$.
* With 60% of the questions answered right with probability $4/5$ and 40% with probability $2/5$,
  the probability of a right majority is $16/25 = 0.64$ for one vote and $424/625 = 0.6784$ for
  three; its limit is $3/5$. Along odd vote counts it increases up to seven and then decreases.

## Results

* `majority_succ_sub`: the gain of two more votes on one question.
* `mixture_majority_succ_sub`: the gain over several questions.
* `tendsto_mixture_majority`: the limit with many votes.
* `majority_vote_example`: the example.

## Implementation notes

The probability $M_k(p)$ is `binomTail (2 * k + 1) (k + 1) p` of
`MathlibExt.Probability.Distributions.BinomialTail`, a polynomial in a real number $p$, so the
identities hold for every real $p$. The gain follows from adding one trial twice, and the limit
from the bound $M_k(q) \le 4^k q^{k+1} (1 - q)^k$ for $0 \le q \le 1/2$. `majorityLimit` is the
limit $L$.

## References

* X. Wang and others, *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
  ICLR 2023 (not read; unverified), for the majority of several sampled answers.
* Condorcet's jury theorem, Wikipedia, section *Proof 1: Calculating the probability that two
  additional voters change the outcome*: https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem
  (not read; unverified).
* L. Chen, J. Q. Davis, B. Hanin, P. Bailis, I. Stoica, M. Zaharia and J. Zou, *Are More LLM Calls
  All You Need? Towards Scaling Laws of Compound Inference Systems*, Advances in Neural Information
  Processing Systems 37, 2024 (not read; unverified), for votes that first help and then hurt over
  questions answered right with probabilities above and below one half.
-/

@[expose] public section

namespace MathlibExt.Probability.Distributions.MajorityVoteMixture

open Finset Filter Topology ProbabilityTheory

/-! ### One question -/

/-- **For $2k+1$ independent votes each right with probability $p$, adding two more independent
votes with the same probability changes the probability of a right majority by
$(2p-1)\binom{2k+1}{k}(p(1-p))^{k+1}$: it helps for $1/2<p<1$ and hurts for $0<p<1/2$.** For a
natural number $k$ and a real number $p$, let $M_k(p) = \sum_{i=k+1}^{2k+1} \binom{2k+1}{i} p^i
(1-p)^{2k+1-i}$. For $0 \le p \le 1$ it is a probability: the probability that at least $k + 1$ of
$2k + 1$ independent answers, each right with probability $p$, are right, that is, that the majority
of the answers is right. Then, for every $k$ and every real $p$:

1. $M_{k+1}(p) - M_k(p) = (2p - 1) \binom{2k+1}{k} (p(1 - p))^{k+1}$;
2. if $1/2 < p < 1$, then $M_k(p) < M_{k+1}(p)$;
3. if $0 < p < 1/2$, then $M_{k+1}(p) < M_k(p)$;
4. if $p$ is $0$, $1/2$ or $1$, then $M_{k+1}(p) = M_k(p)$.

Source: items 1 to 4 are in the article *Condorcet's jury theorem* of Wikipedia, section *Proof 1:
Calculating the probability that two additional voters change the outcome*,
https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified), which computes the
change of the probability of a right majority when two voters are added, through the case in which
they decide the outcome, and shows that two more voters help for $1/2 < p < 1$, hurt for $0 < p <
1/2$, and leave the probability unchanged at $p=0$, $p=1/2$ and $p=1$. Derived here: item 1 as a
polynomial identity for every real $p$, with its proof. For language models, X. Wang and others,
*Self-Consistency Improves Chain of Thought Reasoning in Language Models*, ICLR 2023 (not read;
unverified) select a most frequent answer, which need not have a strict majority. -/
theorem majority_succ_sub (k : ℕ) (p : ℝ) :
    binomTail (2 * (k + 1) + 1) (k + 2) p - binomTail (2 * k + 1) (k + 1) p =
      (2 * p - 1) * ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) ∧
    (1 / 2 < p → p < 1 →
      binomTail (2 * k + 1) (k + 1) p < binomTail (2 * (k + 1) + 1) (k + 2) p) ∧
    (0 < p → p < 1 / 2 →
      binomTail (2 * (k + 1) + 1) (k + 2) p < binomTail (2 * k + 1) (k + 1) p) ∧
    (p = 0 ∨ p = 1 / 2 ∨ p = 1 →
      binomTail (2 * (k + 1) + 1) (k + 2) p = binomTail (2 * k + 1) (k + 1) p) := by
  set n := 2 * k + 1 with hn
  have hgain : binomTail (2 * (k + 1) + 1) (k + 2) p - binomTail n (k + 1) p =
      (2 * p - 1) * ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) := by
    have e1 : 2 * (k + 1) + 1 = (n + 1) + 1 := by omega
    have h1 := binomTail_succ_trials (n + 1) (k + 1) p
    have h2 := binomTail_succ_trials n (k + 1) p
    have h3 := binomTail_eq_mass_add_of_le (show k + 1 ≤ n by omega) p
    rw [e1, show k + 2 = k + 1 + 1 by ring, h1, h2, h3]
    have e2 : n + 1 - (k + 1) = k + 1 := by omega
    have e3 : n - (k + 1) = k := by omega
    have hc1 : ((n + 1).choose (k + 1) : ℝ) = 2 * ((2 * k + 1).choose k : ℝ) := by
      rw [hn, Nat.choose_succ_succ, Nat.choose_symm_half]
      push_cast
      ring
    have hc2 : (n.choose (k + 1) : ℝ) = ((2 * k + 1).choose k : ℝ) := by
      rw [hn, Nat.choose_symm_half]
    rw [e2, e3, hc1, hc2, mul_pow]
    ring
  have hC : (0 : ℝ) < ((2 * k + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨hgain, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have : 0 < (2 * p - 1) * ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) :=
      mul_pos (mul_pos (by linarith) hC) (pow_pos (mul_pos (by linarith) (by linarith)) _)
    linarith
  · have : (2 * p - 1) * ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hC)
        (pow_pos (mul_pos h1 (by linarith)) _)
    linarith
  · have : (2 * p - 1) * ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) = 0 := by
      rcases h with rfl | rfl | rfl <;> norm_num
    linarith

/-! ### Several questions -/

/-- **For finitely many questions with weights $m(x)$ and independent votes given question $x$, each
right with probability $p(x)$, going from $2k+1$ to $2k+3$ votes changes the weighted sum of
right-majority probabilities by $\binom{2k+1}{k}\sum_x m(x)(2p(x)-1)(p(x)(1-p(x)))^{k+1}$.** For a
natural number $k$ and a real number $p$, let $M_k(p) = \sum_{i=k+1}^{2k+1} \binom{2k+1}{i} p^i
(1-p)^{2k+1-i}$. For $0 \le p \le 1$ it is a probability: the probability that at least $k + 1$ of
$2k + 1$ independent answers, each right with probability $p$, are right, that is, that the majority
of the answers is right. Let $X$ be a finite set of questions, with weights $m(x)$ (any real
numbers; the shares of the questions when they are nonnegative and sum to $1$) and real numbers
$p(x)$ (the probabilities of a right answer to the question $x$ when they lie in $[0, 1]$). Let
$A_k = \sum_x m(x) M_k(p(x))$; when the weights are shares and the $p(x)$ probabilities, this is the
expected share of right majorities when each question is answered $2k + 1$ times independently. One
answer per question gives $A_0 = \sum_x m(x) M_0(p(x))$, with $M_0(p) = p$. Then, for every $k$:

1. $A_{k+1} - A_k = \binom{2k+1}{k} \sum_x m(x)(2p(x) - 1)(p(x)(1 - p(x)))^{k+1}$;
2. $A_0 < A_1$ if and only if $\sum_x m(x) p(x)(1 - p(x))(2p(x) - 1) > 0$.

Source: Derived here. The voting application is motivated by the most frequent answer among sampled
reasoning paths in X. Wang and others, *Self-Consistency Improves Chain of Thought Reasoning in
Language Models*, ICLR 2023 (not read; unverified). -/
theorem mixture_majority_succ_sub {ι : Type*} [Fintype ι] (m p : ι → ℝ) (k : ℕ) :
    ∑ x, m x * binomTail (2 * (k + 1) + 1) (k + 2) (p x) -
        ∑ x, m x * binomTail (2 * k + 1) (k + 1) (p x) =
      ((2 * k + 1).choose k : ℝ) * ∑ x, m x * (2 * p x - 1) * (p x * (1 - p x)) ^ (k + 1) ∧
    (∑ x, m x * binomTail 1 1 (p x) < ∑ x, m x * binomTail 3 2 (p x) ↔
      0 < ∑ x, m x * (p x * (1 - p x) * (2 * p x - 1))) := by
  have hgain : ∀ k : ℕ, ∑ x, m x * binomTail (2 * (k + 1) + 1) (k + 2) (p x) -
      ∑ x, m x * binomTail (2 * k + 1) (k + 1) (p x) =
        ((2 * k + 1).choose k : ℝ) * ∑ x, m x * (2 * p x - 1) * (p x * (1 - p x)) ^ (k + 1) := by
    intro k
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sub, (majority_succ_sub k (p x)).1]
    ring
  refine ⟨hgain k, ?_⟩
  have h0 := hgain 0
  simp only [mul_zero, zero_add, Nat.reduceMul, Nat.reduceAdd, Nat.choose_zero_right,
    Nat.cast_one, one_mul, pow_one] at h0
  rw [← sub_pos, h0]
  have e : ∑ x, m x * (2 * p x - 1) * (p x * (1 - p x)) =
      ∑ x, m x * (p x * (1 - p x) * (2 * p x - 1)) := sum_congr rfl fun x _ => by ring
  rw [e]

/-! ### Many votes -/

/-- **Step function giving the limiting probability of a right majority for independent votes with
common success probability $q \in [0,1]$.** For a real number $q$, $L(q) = 1$ if $q > 1/2$, $L(q) =
1/2$ if $q = 1/2$, and $L(q) = 0$ if $q < 1/2$.

Source: Introduced here as notation for the independent-vote limits in Condorcet's jury theorem:
https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified). -/
noncomputable def majorityLimit (q : ℝ) : ℝ :=
  if 1 / 2 < q then 1 else if q = 1 / 2 then 1 / 2 else 0

-- The terms of the tail are nonnegative for a probability.
private theorem binomTail_nonneg {n k : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ binomTail n k q :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (by linarith) _)

/-- **For finitely many questions with independent votes given each question, the weighted sum of
right-majority probabilities tends along odd vote counts to the total weight with single-vote
success probability above one half plus half the weight at one half.** For a natural number $k$ and
a real number $p$, let $M_k(p) = \sum_{i=k+1}^{2k+1} \binom{2k+1}{i} p^i (1-p)^{2k+1-i}$. For $0 \le
p \le 1$ it is a probability: the probability that at least $k + 1$ of $2k + 1$ independent answers,
each right with probability $p$, are right, that is, that the majority of the answers is right. Let
$L(q)$ be $1$ if $q > 1/2$, $1/2$ if $q = 1/2$ and $0$ if $q < 1/2$. Then:

1. $M_k(p) + M_k(1 - p) = 1$ for every $k$ and every real $p$;
2. for $0 \le q \le 1/2$ and every $k$, $M_k(q) \le q (4q(1 - q))^k$: the bound is $0$ for
   $q = 0$ and decreases geometrically in $k$ for $0 < q < 1/2$, since then $4q(1 - q) < 1$;
3. for $0 \le q \le 1$, $M_k(q)$ tends to $L(q)$ as $k \to \infty$;
4. for a finite set of questions with weights $m(x)$ (any real numbers) and probabilities
   $p(x) \in [0, 1]$ of a right answer, $\sum_x m(x) M_k(p(x))$ tends to $\sum_x m(x) L(p(x))$ as
   $k \to \infty$: when the weights are nonnegative and sum to $1$, the weight of the questions with
   $p(x) > 1/2$ plus half of the weight of those with $p(x) = 1/2$.

Source: The limit in item 3 is the classical independent-vote limit of Condorcet's jury theorem,
with the below-half case obtained by exchanging right and wrong and the fair case by symmetry:
https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified). Derived here: the
symmetry as a polynomial identity, the geometric bound and the finite weighted limit. The voting
application is motivated by the most frequent answer among sampled reasoning paths in X. Wang and
others, *Self-Consistency Improves Chain of Thought Reasoning in Language Models*, ICLR 2023 (not
read; unverified). -/
theorem tendsto_mixture_majority {ι : Type*} [Fintype ι] :
    (∀ (k : ℕ) (p : ℝ),
      binomTail (2 * k + 1) (k + 1) p + binomTail (2 * k + 1) (k + 1) (1 - p) = 1) ∧
    (∀ (k : ℕ) (q : ℝ), 0 ≤ q → q ≤ 1 / 2 →
      binomTail (2 * k + 1) (k + 1) q ≤ q * (4 * q * (1 - q)) ^ k) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      Tendsto (fun k : ℕ => binomTail (2 * k + 1) (k + 1) q) atTop (𝓝 (majorityLimit q))) ∧
    ∀ m p : ι → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ 1) →
      Tendsto (fun k : ℕ => ∑ x, m x * binomTail (2 * k + 1) (k + 1) (p x)) atTop
        (𝓝 (∑ x, m x * majorityLimit (p x))) := by
  -- the symmetry
  have hsymm : ∀ (k : ℕ) (p : ℝ),
      binomTail (2 * k + 1) (k + 1) p + binomTail (2 * k + 1) (k + 1) (1 - p) = 1 := by
    intro k p
    set n := 2 * k + 1 with hn
    have hrefl : binomTail n (k + 1) (1 - p) =
        ∑ j ∈ Icc 0 k, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      rw [binomTail]
      refine sum_bij' (fun i _ => n - i) (fun j _ => n - j) (fun i hi => ?_) (fun j hj => ?_)
        (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_)
      · simp only [mem_Icc] at hi ⊢; omega
      · simp only [mem_Icc] at hj ⊢; omega
      · simp only [mem_Icc] at hi; omega
      · simp only [mem_Icc] at hj; omega
      · simp only [mem_Icc] at hi
        rw [Nat.choose_symm hi.2, Nat.sub_sub_self hi.2, sub_sub_cancel]
        ring
    have hsplit : Icc 0 n = Icc 0 k ∪ Icc (k + 1) n := by
      ext i
      simp only [mem_Icc, mem_union]
      omega
    have hdisj : Disjoint (Icc 0 k) (Icc (k + 1) n) := by
      rw [disjoint_left]
      intro i hi hi'
      simp only [mem_Icc] at hi hi'
      omega
    have htot := binomTail_zero n p
    rw [binomTail, hsplit, sum_union hdisj] at htot
    rw [hrefl, binomTail]
    linarith
  -- the geometric bound
  have hgeom : ∀ (k : ℕ) (q : ℝ), 0 ≤ q → q ≤ 1 / 2 →
      binomTail (2 * k + 1) (k + 1) q ≤ q * (4 * q * (1 - q)) ^ k := by
    intro k q h0 h1
    set n := 2 * k + 1 with hn
    have hq1 : 0 ≤ 1 - q := by linarith
    have hterm : ∀ i ∈ Icc (k + 1) n, (n.choose i : ℝ) * q ^ i * (1 - q) ^ (n - i) ≤
        (n.choose i : ℝ) * (q ^ (k + 1) * (1 - q) ^ k) := by
      intro i hi
      simp only [mem_Icc] at hi
      have hd : q ^ (i - (k + 1)) ≤ (1 - q) ^ (i - (k + 1)) :=
        pow_le_pow_left₀ h0 (by linarith) _
      have e1 : q ^ i = q ^ (k + 1) * q ^ (i - (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have e2 : (1 - q) ^ k = (1 - q) ^ (n - i) * (1 - q) ^ (i - (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, e2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_left hd
        (mul_nonneg (pow_nonneg h0 (k + 1)) (pow_nonneg hq1 (n - i)))
      nlinarith [this]
    -- half of the binomial coefficients, by the symmetry at one half
    have hchoose : ∑ i ∈ Icc (k + 1) n, (n.choose i : ℝ) = 4 ^ k := by
      have h := hsymm k (1 / 2)
      simp only [binomTail, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      have e : ∀ i ∈ Icc (k + 1) n, (n.choose i : ℝ) * (1 / 2) ^ i * (1 / 2) ^ (n - i) =
          (n.choose i : ℝ) * (1 / 2) ^ n := by
        intro i hi
        simp only [mem_Icc] at hi
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.2]
      rw [sum_congr rfl e, ← sum_mul] at h
      have e2 : ((1 : ℝ) / 2) ^ n = (1 / 4) ^ k / 2 := by
        rw [hn, pow_succ, pow_mul]
        norm_num
        ring
      have e3 : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      rw [e2] at h
      set S := ∑ i ∈ Icc (k + 1) n, (n.choose i : ℝ)
      calc S = S * ((4 : ℝ) ^ k * (1 / 4) ^ k) := by rw [e3, mul_one]
        _ = 4 ^ k * (S * ((1 / 4) ^ k / 2) + S * ((1 / 4) ^ k / 2)) := by ring
        _ = 4 ^ k := by rw [h, mul_one]
    calc binomTail n (k + 1) q
        ≤ ∑ i ∈ Icc (k + 1) n, (n.choose i : ℝ) * (q ^ (k + 1) * (1 - q) ^ k) :=
          sum_le_sum hterm
      _ = (∑ i ∈ Icc (k + 1) n, (n.choose i : ℝ)) * (q ^ (k + 1) * (1 - q) ^ k) := by
          rw [sum_mul]
      _ = q * (4 * q * (1 - q)) ^ k := by
          rw [hchoose, mul_pow, mul_pow, pow_succ]
          ring
  -- below one half the tail tends to `0`
  have hlow : ∀ q : ℝ, 0 ≤ q → q < 1 / 2 →
      Tendsto (fun k : ℕ => binomTail (2 * k + 1) (k + 1) q) atTop (𝓝 0) := by
    intro q h0 h1
    have hr0 : 0 ≤ 4 * q * (1 - q) := mul_nonneg (by linarith) (by linarith)
    have hr1 : 4 * q * (1 - q) < 1 := by nlinarith
    have hup : Tendsto (fun k : ℕ => q * (4 * q * (1 - q)) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul q
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => binomTail_nonneg h0 (by linarith)) fun k => hgeom k q h0 h1.le
  have hone : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      Tendsto (fun k : ℕ => binomTail (2 * k + 1) (k + 1) q) atTop (𝓝 (majorityLimit q)) := by
    intro q h0 h1
    by_cases hgt : 1 / 2 < q
    · have hlim := (hlow (1 - q) (by linarith) (by linarith)).const_sub 1
      rw [sub_zero] at hlim
      simp only [majorityLimit, hgt, ↓reduceIte]
      refine hlim.congr fun k => ?_
      linarith [hsymm k q]
    · by_cases heq : q = 1 / 2
      · subst heq
        simp only [majorityLimit, lt_irrefl, ↓reduceIte]
        refine tendsto_const_nhds.congr fun k => ?_
        have h := hsymm k (1 / 2)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
        linarith
      · have hlt : q < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
        simp only [majorityLimit, hgt, heq, ↓reduceIte]
        exact hlow q h0 hlt
  refine ⟨hsymm, hgeom, hone, fun m p hp => ?_⟩
  exact tendsto_finsetSum _ fun x _ => (hone (p x) (hp x).1 (hp x).2).const_mul (m x)

/-! ### An example where votes first help, then hurt -/

-- One answer is right with the probability of a right answer.
private theorem binomTail_one_one (q : ℝ) : binomTail 1 1 q = q := by
  simp [binomTail]

-- Three answers, from the gain of two more votes.
private theorem binomTail_three_two (q : ℝ) :
    binomTail 3 2 q = q + (2 * q - 1) * (q * (1 - q)) := by
  have h := (majority_succ_sub 0 q).1
  simp only [mul_zero, zero_add, Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one] at h
  rw [binomTail_one_one] at h
  linarith

-- The sign of the gain in the example: positive up to `k = 2`, negative from `k = 3` on.
private theorem example_gain_sign (k : ℕ) :
    (0 < 9 * (4 : ℝ) ^ (k + 1) - 2 * 6 ^ (k + 1) ↔ k ≤ 2) ∧
      (9 * (4 : ℝ) ^ (k + 1) - 2 * 6 ^ (k + 1) < 0 ↔ 3 ≤ k) := by
  have hlt : ∀ j : ℕ, 3 ≤ j → 9 * (4 : ℝ) ^ (j + 1) < 2 * 6 ^ (j + 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih =>
      rw [pow_succ, pow_succ (6 : ℝ)]
      have h6 : (0 : ℝ) < 6 ^ (j + 1) := by positivity
      nlinarith
  have hpos : ∀ j : ℕ, j ≤ 2 → 0 < 9 * (4 : ℝ) ^ (j + 1) - 2 * 6 ^ (j + 1) := by
    intro j hj
    interval_cases j <;> norm_num
  refine ⟨⟨fun h => ?_, hpos k⟩, ⟨fun h => ?_, fun h => by linarith [hlt k h]⟩⟩
  · by_contra hk
    linarith [hlt k (by omega)]
  · by_contra hk
    linarith [hpos k (by omega)]

/-- **For conditionally independent votes with success probability $4/5$ on 60% of questions and
$2/5$ on the rest, the probability of a right majority increases up to seven votes and then
decreases along odd vote counts.** For a natural number $k$ and a real number $p$, let $M_k(p) =
\sum_{i=k+1}^{2k+1} \binom{2k+1}{i} p^i (1-p)^{2k+1-i}$. For $0 \le p \le 1$ it is a probability:
the probability that at least $k + 1$ of $2k + 1$ independent answers, each right with probability
$p$, are right, that is, that the majority of the answers is right. Take two questions with the
weights $3/5$ and $2/5$, answered right with the probabilities $4/5$ and $2/5$, and let $A_k = (3/5)
M_k(4/5) + (2/5) M_k(2/5)$ be the expected weighted share of right majorities with $2k + 1$
independent answers per question. Then:

1. the average probability of a right answer is $(3/5)(4/5) + (2/5)(2/5) = 16/25$;
2. one answer per question is right with the probability $A_0 = 16/25$;
3. the majority of three answers is right with the probability $A_1 = 424/625$;
4. $A_k$ tends to $3/5$, less than $A_0$;
5. $A_k < A_{k+1}$ exactly when $k \le 2$, and $A_{k+1} < A_k$ exactly when $k \ge 3$: the expected
   weighted share increases up to seven answers and decreases thereafter, so seven is best among odd
   counts.

Source: That majority-vote accuracy over questions with success probabilities above and below one
half can first increase and then decrease with the number of votes is shown in L. Chen, J. Q. Davis,
B. Hanin, P. Bailis, I. Stoica, M. Zaharia and J. Zou, *Are More LLM Calls All You Need? Towards
Scaling Laws of Compound Inference Systems*, Advances in Neural Information Processing Systems 37,
2024 (not read; unverified). Derived here: the stated numerical example and its exact turning point.
X. Wang and others, *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
International Conference on Learning Representations (ICLR) 2023 (not read; unverified), select a
most frequent answer among sampled reasoning paths, which need not have a strict majority. -/
theorem majority_vote_example :
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * (![4 / 5, 2 / 5] : Fin 2 → ℝ) x = 16 / 25 ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 1 1 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) =
      16 / 25 ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 3 2 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) =
      424 / 625 ∧
    Tendsto (fun k : ℕ => ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
      binomTail (2 * k + 1) (k + 1) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x)) atTop (𝓝 (3 / 5)) ∧
    ∀ k : ℕ,
      (∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
          binomTail (2 * k + 1) (k + 1) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) <
        ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
          binomTail (2 * (k + 1) + 1) (k + 2) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) ↔ k ≤ 2) ∧
      (∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
          binomTail (2 * (k + 1) + 1) (k + 2) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) <
        ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
          binomTail (2 * k + 1) (k + 1) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) ↔ 3 ≤ k) := by
  set m : Fin 2 → ℝ := ![3 / 5, 2 / 5] with hm
  set p : Fin 2 → ℝ := ![4 / 5, 2 / 5] with hp
  refine ⟨?_, ?_, ?_, ?_, fun k => ?_⟩
  · simp [hm, hp, Fin.sum_univ_two]
    norm_num
  · simp [hm, hp, Fin.sum_univ_two, binomTail_one_one]
    norm_num
  · simp [hm, hp, Fin.sum_univ_two, binomTail_three_two]
    norm_num
  · have hpr : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := by
      intro x
      fin_cases x <;> simp [hp] <;> norm_num
    have h := (tendsto_mixture_majority (ι := Fin 2)).2.2.2 m p hpr
    have hlim : ∑ x, m x * majorityLimit (p x) = 3 / 5 := by
      simp [hm, hp, Fin.sum_univ_two, majorityLimit]
      norm_num
    rwa [hlim] at h
  · have hC : (0 : ℝ) < ((2 * k + 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hS : ∑ x, m x * (2 * p x - 1) * (p x * (1 - p x)) ^ (k + 1) =
        (9 * (4 : ℝ) ^ (k + 1) - 2 * 6 ^ (k + 1)) / 25 ^ (k + 2) := by
      simp only [hm, hp, Fin.sum_univ_two]
      norm_num
      rw [div_pow, div_pow, pow_succ (25 : ℝ) (k + 1)]
      field_simp
      ring
    have hgain := (mixture_majority_succ_sub m p k).1
    rw [hS] at hgain
    have hD : (0 : ℝ) < 25 ^ (k + 2) := by positivity
    have hCD : 0 < ((2 * k + 1).choose k : ℝ) / 25 ^ (k + 2) := div_pos hC hD
    have hform : ((2 * k + 1).choose k : ℝ) * ((9 * (4 : ℝ) ^ (k + 1) - 2 * 6 ^ (k + 1)) /
        25 ^ (k + 2)) = ((2 * k + 1).choose k : ℝ) / 25 ^ (k + 2) *
          (9 * (4 : ℝ) ^ (k + 1) - 2 * 6 ^ (k + 1)) := by ring
    rw [hform] at hgain
    obtain ⟨h1, h2⟩ := example_gain_sign k
    refine ⟨⟨fun h => h1.mp ?_, fun h => ?_⟩, ⟨fun h => h2.mp ?_, fun h => ?_⟩⟩
    · by_contra hn
      nlinarith
    · nlinarith [h1.mpr h]
    · by_contra hn
      nlinarith
    · nlinarith [h2.mpr h]

end MathlibExt.Probability.Distributions.MajorityVoteMixture
