/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Distributions.BinomialTail
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Algebra.Order.Chebyshev

/-!
# A jury that sometimes gives one common verdict

Condorcet's jury theorem says that the majority of many independent voters, each right with
probability $p > 1/2$, is almost always right. What happens if all voters sometimes give one common
verdict?

Consider $n \ge 1$ voters and $0 \le c,p \le 1$. With probability $c$ all voters give one common
verdict, right with probability $p$, and otherwise they vote independently, each right with
probability $p$. Let $M_n(p)$ be the probability that the majority of $n$ independent votes is
right. The votes are tuples of right and wrong votes with explicit weights, so that every
probability is a finite sum.

* `juryLaw`, `majorityRight`: the weights of the votes, and the probability that the majority is
  right.
* `majorityRight_eq`: for $n \ge 1$ the majority is right with probability $cp + (1 - c)M_n(p)$; for
  $0 \le p \le 1$ and $c \le 1$ this never exceeds the ceiling $1 - c(1 - p)$, and for
  $1/2 < p \le 1$ it tends to the ceiling as $n \to \infty$.
* `independent_majority_beats`: for $1/2 \le p \le 1$ and $c \le 1$, if $m \ge 1$ and $e^{-2m(p -
  1/2)^2} \le c(1 - p)$, the majority of $m$ independent votes beats every copying majority with $n
  \ge 1$. For $1/2 < p < 1$ and $0 < c \le 1$, some independent majority beats all these copying
  majorities.
* `variance_weighted_mean`: for $n \ge 1$ variables with equal variances $s$ and equal covariances
  $\kappa$ between distinct variables, the mean has variance $\kappa + (s - \kappa)/n$, and for
  $\kappa \le s$ no weighted sum with weights of sum $1$ has a smaller one.
* `share_mean_variance`: for $n \ge 1$ the share of right votes has mean $p$ and variance $p(1 -
  p)(c + (1 - c)/n)$, at least $c\,p(1 - p)$ for $0 \le p \le 1$ and $c \le 1$.

**Reading.** What limits this jury is what its voters have in common: no number of voters removes
the risk $c(1 - p)$ that the common verdict is wrong. For $p = 7/10$ and $c = 1/10$ the ceiling is
$97/100$: the majority of $21$ independent votes beats the majority of any number of copying ones,
and $19$ independent votes are not enough. Nothing is claimed on how to measure $c$, on voters of
different quality or on other forms of dependence.

## References

* M. J. A. N. de Caritat, marquis de Condorcet, *Essai sur l'application de l'analyse à la
  probabilité des décisions rendues à la pluralité des voix*, 1785 (not read; unverified)
* *Condorcet's jury theorem*, Wikipedia, introduction and section *Proofs*, Proofs 1 and 2:
  https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified)
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58, 1963 (not read; unverified)
* Valiant and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1,
  §2, Lemma 2.2 (not read; unverified)
* L. Kish, *Survey Sampling*, Wiley, 1965 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.CommonVerdictJury

open Finset Filter Topology Real
open MathlibExt.Probability.FiniteProbability (expectation variance covariance)

/-- **The weights of the votes of a jury that sometimes gives one common verdict.** Let $n$ voters
each vote right or wrong, and let $c$ and $p$ be real numbers. A tuple $x$ of $n$ votes gets the
weight

$$w(x) = c\,\bigl(p\,[x \text{ all right}] + (1 - p)\,[x \text{ all wrong}]\bigr) + (1 - c)
\prod_{i=1}^{n} q(x_i),$$

where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise, and $q(x_i)$ is $p$ if the vote
$x_i$ is right and $1 - p$ if it is wrong. The weights are read as probabilities only for $0 \le c
\le 1$ and $0 \le p \le 1$. Then, with probability $c$, all voters give one common verdict, right
with probability $p$, and otherwise they vote independently, each right with probability $p$.

Source: introduced here. -/
noncomputable def juryLaw (c p : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  c * ((if ∀ i, x i = true then p else 0) + (if ∀ i, x i = false then 1 - p else 0)) +
    (1 - c) * ∏ i, if x i then p else 1 - p

/-- **The total weight of a strict right majority in a jury that sometimes gives one common
verdict.** Let $c$ and $p$ be real numbers and $n$ a number of voters, each voting right or wrong,
and give a tuple $x$ of $n$ votes the weight

$$w(x) = c\,\bigl(p\,[x \text{ all right}] + (1 - p)\,[x \text{ all wrong}]\bigr) + (1 - c)
\prod_{i=1}^{n} q(x_i),$$

where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise, and $q(x_i)$ is $p$ if the vote
$x_i$ is right and $1 - p$ if it is wrong. The number $P_n(c)$ is the sum of the weights of the
tuples in which more than $n/2$ votes are right. Write $M_n(p) = P_n(0)$. For $0 \le p \le 1$ this
is the probability of a strict right majority among $n$ independent votes, each right with
probability $p$.

Source: for $c = 0$, odd $n$ and $0 \le p \le 1$, this is the independent majority probability in
Condorcet's jury theorem: https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read;
unverified). The notation for the total weight in the mixture is introduced here. -/
noncomputable def majorityRight (c p : ℝ) (n : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, juryLaw c p x *
    if n < 2 * (univ.filter fun i => x i = true).card then 1 else 0

/-! ### Independent votes -/

-- The number of right votes, as a real number.
private theorem card_filter_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (((univ.filter fun i => x i = true).card : ℕ) : ℝ) =
      ∑ i, if x i = true then (1 : ℝ) else 0 := by
  rw [sum_boole]

-- Sums over the votes of `n` independent voters of a function of the number of right votes are
-- binomial sums.
private theorem sum_indep_count (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) *
      f (univ.filter fun i => x i = true).card =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * f k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => univ.filter fun i => x i = true
      invFun := fun t i => decide (i ∈ t)
      left_inv := fun x => by funext i; cases h : x i <;> simp [h]
      right_inv := fun t => by ext i; simp }
  have hw : ∀ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) =
      p ^ (e x).card * (1 - p) ^ (n - (e x).card) := by
    intro x
    rw [prod_ite, prod_const, prod_const]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
    rw [card_univ, Fintype.card_fin] at h
    congr 2
    change (univ.filter fun i => ¬x i = true).card = n - (univ.filter fun i => x i = true).card
    omega
  calc ∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) *
        f (univ.filter fun i => x i = true).card =
      ∑ x : Fin n → Bool, p ^ (e x).card * (1 - p) ^ (n - (e x).card) * f (e x).card :=
        sum_congr rfl fun x _ => by rw [hw]; rfl
    _ = ∑ t : Finset (Fin n), p ^ t.card * (1 - p) ^ (n - t.card) * f t.card :=
        e.sum_comp (fun t => p ^ t.card * (1 - p) ^ (n - t.card) * f t.card)
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * f k := by
        have h := sum_powerset_apply_card (fun k => p ^ k * (1 - p) ^ (n - k) * f k)
          (x := (univ : Finset (Fin n)))
        simp only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        rw [h]
        refine sum_congr rfl fun k _ => ?_
        ring

-- The votes of independent voters have total weight `1`.
private theorem sum_indep (p : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, ∏ i, (if x i then p else 1 - p) = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_pi_prod_eq_one
    (p := fun b : Bool => if b then p else 1 - p) (by simp)

-- The weights of independent votes are nonnegative.
private theorem indep_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (x : Fin n → Bool) :
    0 ≤ ∏ i, (if x i then p else 1 - p) :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

-- With `c = 0` the votes are independent.
private theorem juryLaw_zero (p : ℝ) {n : ℕ} (x : Fin n → Bool) :
    juryLaw 0 p x = ∏ i, if x i then p else 1 - p := by
  simp [juryLaw]

-- The common verdict is a tuple of equal votes.
private theorem sum_common (c p : ℝ) {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, c * ((if ∀ i, x i = true then p else 0) +
      (if ∀ i, x i = false then 1 - p else 0)) * g x =
    c * (p * g (fun _ => true) + (1 - p) * g (fun _ => false)) := by
  have h1 : ∀ x : Fin n → Bool, (∀ i, x i = true) ↔ x = fun _ => true :=
    fun x => ⟨fun h => funext h, fun h i => by rw [h]⟩
  have h2 : ∀ x : Fin n → Bool, (∀ i, x i = false) ↔ x = fun _ => false :=
    fun x => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [h1, h2, add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte]
  ring

-- The jury law splits into the common verdict and independent votes.
private theorem sum_juryLaw_mul (c p : ℝ) {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, juryLaw c p x * g x =
      c * (p * g (fun _ => true) + (1 - p) * g (fun _ => false)) +
        (1 - c) * ∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) * g x := by
  simp only [juryLaw, add_mul, sum_add_distrib]
  rw [sum_common]
  simp only [mul_assoc, ← mul_sum]

/-! ### The binomial tail of an odd majority -/

-- From `2m + 1` to `2m + 3` voters the majority gains `C(2m+1, m+1) (pq)^{m+1} (2p - 1)`.
private theorem binomTail_odd_step (p : ℝ) (m : ℕ) :
    ProbabilityTheory.binomTail (2 * m + 3) (m + 2) p =
      ProbabilityTheory.binomTail (2 * m + 1) (m + 1) p +
        ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
  have h1 := ProbabilityTheory.binomTail_succ_trials (2 * m + 2) (m + 1) p
  have h2 := ProbabilityTheory.binomTail_succ_trials (2 * m + 1) (m + 1) p
  have h3 := ProbabilityTheory.binomTail_eq_mass_add_of_le (n := 2 * m + 1) (k := m + 1)
    (by omega) p
  have hc : ((2 * m + 2).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose (m + 1) : ℝ) := by
    have e1 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ' (2 * m + 1) m
    have e2 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1
      omega
    rw [e1, e2]
    push_cast
    ring
  rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring, h1,
    show 2 * m + 2 = (2 * m + 1) + 1 by ring, h2, h3, hc,
    show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, show 2 * m + 1 - (m + 1) = m by omega,
    mul_pow, pow_succ (1 - p) m]
  ring

-- For `1/2 ≤ p ≤ 1` the majority of an odd number of independent voters is right with
-- probability at least `p`.
private theorem le_binomTail_odd {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    p ≤ ProbabilityTheory.binomTail (2 * m + 1) (m + 1) p := by
  induction m with
  | zero =>
    simp [ProbabilityTheory.binomTail]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, binomTail_odd_step]
    have : 0 ≤ ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by linarith)
        (by linarith)) _)) (by linarith)
    linarith

/-! ### Hoeffding's bound for the majority -/

-- Hoeffding's bound: for `1/2 ≤ p ≤ 1` and `m ≥ 1`, the majority of `m` independent voters is
-- wrong with probability less than `e^{-2m(p - 1/2)²}`.
private theorem wrong_majority_lt {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
      (if m < 2 * (univ.filter fun i => x i = true).card then 1 else 0) <
      exp (-2 * m * (p - 1 / 2) ^ 2) := by
  have hp0 : 0 ≤ p := by linarith
  have hl0 : 0 ≤ 4 * (p - 1 / 2) := by linarith
  have hw0 := indep_nonneg hp0 hp1 (n := m)
  -- the probability of a wrong majority
  have hab : ∀ x : Fin m → Bool,
      (if m < 2 * (univ.filter fun i => x i = true).card then (1 : ℝ) else 0) +
      (if 2 * (((univ.filter fun i => x i = true).card : ℕ) : ℝ) ≤ m then 1 else 0) = 1 := by
    intro x
    by_cases h : m < 2 * (univ.filter fun i => x i = true).card
    · have h' : ¬ 2 * (((univ.filter fun i => x i = true).card : ℕ) : ℝ) ≤ m := by
        rw [not_le]; exact_mod_cast h
      simp [h, h']
    · have h' : 2 * (((univ.filter fun i => x i = true).card : ℕ) : ℝ) ≤ m := by
        rw [not_lt] at h; exact_mod_cast h
      simp [h, h']
  have hsplit : ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        (if m < 2 * (univ.filter fun i => x i = true).card then 1 else 0) +
      ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        (if 2 * (((univ.filter fun i => x i = true).card : ℕ) : ℝ) ≤ m then 1 else 0) = 1 := by
    rw [← sum_add_distrib]
    refine (sum_congr rfl fun x _ => ?_).trans (sum_indep p m)
    rw [← mul_add, hab x, mul_one]
  -- the Chernoff bound, strict at the tuple of right votes
  have hchern : ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        (if 2 * (((univ.filter fun i => x i = true).card : ℕ) : ℝ) ≤ m then 1 else 0) <
      ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        exp (4 * (p - 1 / 2) * (m / 2 - ((univ.filter fun i => x i = true).card : ℕ))) := by
    refine sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw0 x))
      ⟨fun _ => true, mem_univ _, ?_⟩
    · split_ifs with h
      · exact one_le_exp (mul_nonneg hl0 (by linarith))
      · exact (exp_pos _).le
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc : (univ.filter fun i : Fin m => (fun _ => true) i = true).card = m := by simp
      rw [hc, ite_eq_right_iff.mpr fun h => absurd h (by linarith)]
      have : 0 < ∏ i : Fin m, (if (fun _ : Fin m => true) i then p else 1 - p) := by
        simp only [↓reduceIte, prod_const, card_univ, Fintype.card_fin]
        exact pow_pos (by linarith) m
      simpa using mul_pos this (exp_pos _)
  -- the moment generating function of the number of right votes
  have hmgf : ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
      exp (4 * (p - 1 / 2) * (m / 2 - ((univ.filter fun i => x i = true).card : ℕ))) =
      exp (4 * (p - 1 / 2) * m / 2) * (p * exp (-(4 * (p - 1 / 2))) + (1 - p)) ^ m := by
    set l := 4 * (p - 1 / 2)
    have e : ∀ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        exp (l * (m / 2 - ((univ.filter fun i => x i = true).card : ℕ))) =
        exp (l * m / 2) * ∏ i, (if x i then p * exp (-l) else 1 - p) := by
      intro x
      have h1 : ∏ i, (if x i then p * exp (-l) else 1 - p) =
          (∏ i, if x i then p else 1 - p) * ∏ i, (if x i then exp (-l) else 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by split_ifs <;> ring
      have h2 : ∏ i, (if x i then exp (-l) else 1) =
          exp (((univ.filter fun i => x i = true).card : ℕ) * (-l)) := by
        rw [prod_ite, prod_const, prod_const_one, mul_one, exp_nat_mul]
      rw [h1, h2, mul_left_comm, ← exp_add]
      congr 2
      ring
    rw [sum_congr rfl fun x _ => e x, ← mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p * exp (-l) else 1 - p)]
    simp [prod_const]
  -- Hoeffding's lemma
  have hlem : p * exp (-(4 * (p - 1 / 2))) + (1 - p) ≤
      exp ((4 * (p - 1 / 2)) ^ 2 / 8 - 4 * (p - 1 / 2) * p) := by
    have h := finite_hoeffding (fun b : Bool => cond b p (1 - p))
      (fun b => by cases b <;> simp [hp0, hp1]) (by simp) (fun b : Bool => cond b (1 : ℝ) 0) 1
      (fun a a' => by cases a <;> cases a' <;> norm_num) (-(4 * (p - 1 / 2)))
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero,
      one_pow] at h
    have e1 : p * exp (-(4 * (p - 1 / 2))) + (1 - p) = exp (-(4 * (p - 1 / 2)) * p) *
        (p * exp (-(4 * (p - 1 / 2)) * (1 - p)) +
          (1 - p) * exp (-(4 * (p - 1 / 2)) * (0 - p))) := by
      rw [mul_add, mul_left_comm, ← exp_add, mul_left_comm, ← exp_add]
      congr 1
      · congr 2; ring
      · rw [show -(4 * (p - 1 / 2)) * p + -(4 * (p - 1 / 2)) * (0 - p) = 0 by ring, exp_zero,
          mul_one]
    rw [e1, show (4 * (p - 1 / 2)) ^ 2 / 8 - 4 * (p - 1 / 2) * p =
      -(4 * (p - 1 / 2)) * p + (-(4 * (p - 1 / 2))) ^ 2 / 8 by ring, exp_add]
    exact mul_le_mul_of_nonneg_left h (exp_pos _).le
  have hbase0 : 0 ≤ p * exp (-(4 * (p - 1 / 2))) + (1 - p) :=
    add_nonneg (mul_nonneg hp0 (exp_pos _).le) (by linarith)
  have hfin : exp (4 * (p - 1 / 2) * m / 2) *
      exp ((4 * (p - 1 / 2)) ^ 2 / 8 - 4 * (p - 1 / 2) * p) ^ m =
        exp (-2 * m * (p - 1 / 2) ^ 2) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hlem m)
    (exp_pos (4 * (p - 1 / 2) * m / 2)).le
  linarith

/-- **When $n \ge 1$ votes are one common verdict with probability $c$ and independent otherwise,
each right with probability $p$, their majority is right with probability $cp + (1 - c)M_n(p)$,
where $M_n(p)$ is the probability for independent votes; this is at least $p$ for an odd number of
votes, $1/2 \le p \le 1$ and $c \le 1$, at most the ceiling $1 - c(1 - p)$ for $0 \le p \le 1$ and
$c \le 1$, and it tends to the ceiling as $n \to \infty$ for $1/2 < p \le 1$.**

Let $c$ and $p$ be real numbers. For $n$ votes, each right or wrong, give a tuple $x$ of votes the
weight

$$w(x) = c\,\bigl(p\,[x \text{ all right}] + (1 - p)\,[x \text{ all wrong}]\bigr) + (1 - c)
\prod_{i=1}^{n} q(x_i),$$

where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise, and $q(x_i)$ is $p$ if the vote
$x_i$ is right and $1 - p$ if it is wrong. These weights form a law for $0 \le c \le 1$ and $0 \le p
\le 1$: with probability $c$ all votes are one common verdict, right with probability $p$, and
otherwise they are independent, each right with probability $p$. Let $P_n(c)$ be the total weight of
the tuples of $n$ votes in which more than $n/2$ votes are right, and put $M_n(p) = P_n(0)$. For $0
\le p \le 1$, $M_n(p)$ is the probability of a strict right majority among $n$ independent votes.

1. $M_n(p) = \sum_{k = \lfloor n/2 \rfloor + 1}^{n} \binom{n}{k} p^k (1 - p)^{n - k}$ for every $n$.
2. $P_n(c) = cp + (1 - c) M_n(p)$ for every $n \ge 1$.
3. If $1/2 \le p \le 1$, $c \le 1$ and $n$ is odd, then $p \le P_n(c)$.
4. If $0 \le p \le 1$, $c \le 1$ and $n \ge 1$, then $P_n(c) \le 1 - c(1 - p)$, and
   $P_n(c) < 1 - c(1 - p)$ when moreover $c < 1$ and $p < 1$.
5. If $1/2 < p \le 1$, then $P_n(c) \to 1 - c(1 - p)$ as $n \to \infty$.

Source: for $c = 0$ and $0 \le p \le 1$, item 1, the sum of the binomial weights of the majorities,
is in the article *Condorcet's jury theorem* of Wikipedia, section *Proofs*, Proof 2, *Calculating
the probability that the decision is correct*; for $c = 0$, odd $n$ and $1/2 < p < 1$, items 3 and 5
are its Proof 1, *Calculating the probability that two additional voters change the outcome*, and
its introduction: https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified).
Derived here: the mixture with a common verdict, the extension of item 1 to real weights, items 2
and 4, and the remaining cases of items 3 and 5. -/
theorem majorityRight_eq {c p : ℝ} :
    (∀ n : ℕ, majorityRight 0 p n = ProbabilityTheory.binomTail n (n / 2 + 1) p) ∧
    (∀ n : ℕ, 1 ≤ n → majorityRight c p n = c * p + (1 - c) * majorityRight 0 p n) ∧
    (1 / 2 ≤ p → p ≤ 1 → c ≤ 1 → ∀ n, Odd n → p ≤ majorityRight c p n) ∧
    (0 ≤ p → p ≤ 1 → c ≤ 1 → ∀ n, 1 ≤ n → majorityRight c p n ≤ 1 - c * (1 - p) ∧
      (c < 1 → p < 1 → majorityRight c p n < 1 - c * (1 - p))) ∧
    (1 / 2 < p → p ≤ 1 → Tendsto (majorityRight c p) atTop (𝓝 (1 - c * (1 - p)))) := by
  -- independent votes
  have hM : ∀ n : ℕ, majorityRight 0 p n = ProbabilityTheory.binomTail n (n / 2 + 1) p := by
    intro n
    simp only [majorityRight, juryLaw_zero]
    rw [sum_indep_count p n (fun k => if n < 2 * k then 1 else 0), ProbabilityTheory.binomTail]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  -- the common verdict
  have hform : ∀ n : ℕ, 1 ≤ n → majorityRight c p n = c * p + (1 - c) * majorityRight 0 p n := by
    intro n hn
    rw [majorityRight, sum_juryLaw_mul, majorityRight]
    simp only [juryLaw_zero]
    have hn2 : n < 2 * n := by omega
    simp [hn2]
  -- the majority of independent votes is a probability
  have hle1 : 0 ≤ p → p ≤ 1 → ∀ n : ℕ, majorityRight 0 p n ≤ 1 := by
    intro hp0 hp1 n
    refine (sum_le_sum fun x _ => ?_).trans_eq (sum_indep p n)
    rw [juryLaw_zero]
    exact mul_le_of_le_one_right (indep_nonneg hp0 hp1 x) (by split_ifs <;> norm_num)
  have hlt1 : 0 ≤ p → p < 1 → ∀ n : ℕ, 1 ≤ n → majorityRight 0 p n < 1 := by
    intro hp0 hp1 n hn
    refine (sum_lt_sum (fun x _ => ?_) ⟨fun _ => false, mem_univ _, ?_⟩).trans_eq (sum_indep p n)
    · rw [juryLaw_zero]
      exact mul_le_of_le_one_right (indep_nonneg hp0 hp1.le x) (by split_ifs <;> norm_num)
    · rw [juryLaw_zero]
      have hpos : 0 < ∏ i : Fin n, (if (fun _ : Fin n => false) i then p else 1 - p) := by
        simp only [Bool.false_eq_true, ↓reduceIte, prod_const, card_univ, Fintype.card_fin]
        exact pow_pos (by linarith) n
      simpa using hpos
  refine ⟨hM, hform, fun hp hp1 hc n hn => ?_, fun hp0 hp1 hc n hn => ?_, fun hp hp1 => ?_⟩
  · obtain ⟨k, rfl⟩ := hn
    have h := le_binomTail_odd hp hp1 k
    have hk := hM (2 * k + 1)
    rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega] at hk
    rw [← hk] at h
    rw [hform _ (by omega)]
    nlinarith
  · rw [hform n hn]
    have h := hle1 hp0 hp1 n
    refine ⟨by nlinarith, fun hc1 hp1' => ?_⟩
    have h' := hlt1 hp0 hp1' n hn
    nlinarith
  · -- the majority of independent votes tends to `1`, by Hoeffding's bound
    have hd : 0 < (p - 1 / 2) ^ 2 := by positivity
    have hexp : Tendsto (fun n : ℕ => exp (-2 * n * (p - 1 / 2) ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity :
        (0 : ℝ) < 2 * (p - 1 / 2) ^ 2)
      have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    have hM1 : Tendsto (fun n => majorityRight 0 p n) atTop (𝓝 1) := by
      have hup : ∀ᶠ n : ℕ in atTop, majorityRight 0 p n ≤ 1 :=
        Eventually.of_forall (hle1 (by linarith) hp1)
      have hlow : ∀ᶠ n : ℕ in atTop, 1 - exp (-2 * n * (p - 1 / 2) ^ 2) ≤ majorityRight 0 p n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h := wrong_majority_lt hp.le hp1 hn
        simp only [majorityRight, juryLaw_zero] at h ⊢
        linarith
      have h1 : Tendsto (fun n : ℕ => 1 - exp (-2 * n * (p - 1 / 2) ^ 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds hlow hup
    have hlim : Tendsto (fun n => c * p + (1 - c) * majorityRight 0 p n) atTop
        (𝓝 (1 - c * (1 - p))) := by
      have := (tendsto_const_nhds (x := c * p)).add (hM1.const_mul (1 - c))
      convert this using 2
      ring
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hform n hn).symm

/-- **For $1/2 \le p \le 1$ the majority of $m \ge 1$ independent votes, each right with probability
$p$, is wrong with probability less than $e^{-2m(p - 1/2)^2}$; when this bound is at most $c(1 - p)$
and $c \le 1$, the majority of the $m$ independent votes is right more often than that of any number
$n \ge 1$ of copying votes, which are one common verdict with probability $c$; and for $1/2 < p < 1$
and $0 < c \le 1$ such an $m$ exists.**

Let $1/2 \le p \le 1$ and let $c$ be a real number. For $n$ votes, each right or wrong, give a tuple
$x$ of votes the weight

$$w(x) = c\,\bigl(p\,[x \text{ all right}] + (1 - p)\,[x \text{ all wrong}]\bigr) + (1 - c)
\prod_{i=1}^{n} q(x_i),$$

where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise, and $q(x_i)$ is $p$ if the vote
$x_i$ is right and $1 - p$ if it is wrong. These weights form a law for $0 \le c \le 1$: with
probability $c$ all votes are one common verdict, right with probability $p$, and otherwise they are
independent, each right with probability $p$. Let $P_n(c)$ be the total weight of the tuples of $n$
votes in which more than $n/2$ votes are right, and $M_m(p) = P_m(0)$ the probability that the
majority of $m$ independent votes is right.

1. $1 - M_m(p) < e^{-2m(p - 1/2)^2}$ for every $m \ge 1$.
2. If $c \le 1$, $m \ge 1$ and $e^{-2m(p - 1/2)^2} \le c(1 - p)$, then $P_n(c) < M_m(p)$ for every
   $n \ge 1$.
3. If $1/2 < p < 1$ and $0 < c \le 1$, there is an $m$ such that $P_n(c) < M_m(p)$ for every
   $n \ge 1$.

Source: item 1 is a strict form of the Hoeffding bound for the error of an independent majority. For
the independent majority bound, see Valiant and Wootters, *CS265/CME309: Randomized Algorithms and
Probabilistic Analysis*, Lecture 1, §2, Lemma 2.2 (not read; unverified). Derived here: items 2
and 3. -/
theorem independent_majority_beats {c p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (∀ m : ℕ, 1 ≤ m → 1 - majorityRight 0 p m < exp (-2 * m * (p - 1 / 2) ^ 2)) ∧
    (c ≤ 1 → ∀ m : ℕ, 1 ≤ m → exp (-2 * m * (p - 1 / 2) ^ 2) ≤ c * (1 - p) →
      ∀ n, 1 ≤ n → majorityRight c p n < majorityRight 0 p m) ∧
    (1 / 2 < p → 0 < c → c ≤ 1 → p < 1 →
      ∃ m, ∀ n, 1 ≤ n → majorityRight c p n < majorityRight 0 p m) := by
  have hH : ∀ m : ℕ, 1 ≤ m → 1 - majorityRight 0 p m < exp (-2 * m * (p - 1 / 2) ^ 2) := by
    intro m hm
    have h := wrong_majority_lt hp hp1 hm
    simp only [majorityRight, juryLaw_zero] at h ⊢
    exact h
  have hbeat : c ≤ 1 → ∀ m : ℕ, 1 ≤ m → exp (-2 * m * (p - 1 / 2) ^ 2) ≤ c * (1 - p) →
      ∀ n, 1 ≤ n → majorityRight c p n < majorityRight 0 p m := by
    intro hc m hm hexp n hn
    have hceil := ((majorityRight_eq (c := c) (p := p)).2.2.2.1 (by linarith) hp1 hc n hn).1
    have := hH m hm
    linarith
  refine ⟨hH, hbeat, fun hp' hc0 hc hp1' => ?_⟩
  -- a number of independent votes whose Hoeffding bound is below `c (1 - p)`
  have hpos : 0 < c * (1 - p) := mul_pos hc0 (by linarith)
  have hd : 0 < 2 * (p - 1 / 2) ^ 2 := by nlinarith
  have hexp : Tendsto (fun m : ℕ => exp (-2 * m * (p - 1 / 2) ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  obtain ⟨m, hm⟩ := ((hexp.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop 1)).exists
  exact ⟨m, hbeat hc m hm.2 hm.1.le⟩

/-- **For $n \ge 1$ real variables on a finite set with equal variances $s$ and covariance $\kappa$
between distinct variables, weights $w_i$ summing to $1$ give a weighted sum of variance $\kappa +
(s - \kappa)\sum_i w_i^2$. The mean has variance $\kappa + (s - \kappa)/n$ and minimizes variance
among such sums when $\kappa \le s$.**

Let $P$ be real weights on a finite set $A$, not necessarily a law. The mean of a real function $f$
on $A$ is $\sum_{a} P(a) f(a)$, its variance is the mean of $(f - \text{mean of } f)^2$, and the
covariance of $f$ and $g$ is the mean of $(f - \text{mean of } f)(g - \text{mean of } g)$. Let
$X_1, \dots, X_n$ be real functions on $A$ such that every $X_i$ has variance $s$ and every pair
$X_i, X_j$ with $i \ne j$ has covariance $\kappa$.

1. For real weights $w_1, \dots, w_n$ with $\sum_i w_i = 1$, the variance of $\sum_i w_i X_i$ is
   $\kappa + (s - \kappa)\sum_i w_i^2$.
2. If $n \ge 1$, the variance of $\frac{1}{n}\sum_i X_i$ is $\kappa + (s - \kappa)/n$.
3. If $\kappa \le s$, the variance of $\frac{1}{n}\sum_i X_i$ is at most that of $\sum_i w_i X_i$
   for all real weights $w_1, \dots, w_n$ with $\sum_i w_i = 1$.

Source: for a probability law and $s > 0$, the ratio of the variance in item 2 to $s/n$ is the
design effect $1 + (n - 1)\kappa/s$ of L. Kish, *Survey Sampling*, Wiley, 1965 (not read;
unverified). Derived here: items 1 and 3 and the extension of item 2 to arbitrary real weights on
the finite set. -/
theorem variance_weighted_mean {α : Type*} [Fintype α] (P : α → ℝ) {n : ℕ} (X : Fin n → α → ℝ)
    {s κ : ℝ} (hs : ∀ i, variance P (X i) = s)
    (hκ : ∀ i j, i ≠ j → covariance P (X i) (X j) = κ) :
    (∀ w : Fin n → ℝ, ∑ i, w i = 1 →
      variance P (fun a => ∑ i, w i * X i a) = κ + (s - κ) * ∑ i, w i ^ 2) ∧
    (1 ≤ n → variance P (fun a => (∑ i, X i a) / n) = κ + (s - κ) / n) ∧
    (κ ≤ s → ∀ w : Fin n → ℝ, ∑ i, w i = 1 →
      variance P (fun a => (∑ i, X i a) / n) ≤ variance P (fun a => ∑ i, w i * X i a)) := by
  -- the variance of a weighted sum
  have hc : ∀ i j, covariance P (X i) (X j) = κ + (if i = j then s - κ else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [MathlibExt.Probability.FiniteProbability.covariance_self, hs]
      simp
    · rw [hκ i j h]
      simp [h]
  have hgen : ∀ w : Fin n → ℝ, variance P (fun a => ∑ i, w i * X i a) =
      κ * (∑ i, w i) ^ 2 + (s - κ) * ∑ i, w i ^ 2 := by
    intro w
    rw [← MathlibExt.Probability.FiniteProbability.covariance_self,
      MathlibExt.Probability.FiniteProbability.covariance_sum_mul_sum]
    simp only [hc, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sq, sum_mul_sum, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hmean : 1 ≤ n → (fun a => (∑ i, X i a) / n) = fun a => ∑ i, (1 / (n : ℝ)) * X i a :=
    fun _ => funext fun a => by rw [← mul_sum, div_eq_inv_mul, one_div]
  have hmeanv : 1 ≤ n → variance P (fun a => (∑ i, X i a) / n) = κ + (s - κ) / n := by
    intro hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hmean hn, hgen]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨fun w hw => by rw [hgen, hw]; ring, hmeanv, fun hks w hw => ?_⟩
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp at hw
  rw [hmeanv hn, hgen, hw]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := w)
  rw [hw, card_univ, Fintype.card_fin] at hcs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 1 / (n : ℝ) ≤ ∑ i, w i ^ 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  have h2 : (s - κ) / n ≤ (s - κ) * ∑ i, w i ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  linarith

/-- **When $n \ge 1$ votes are one common verdict with probability $c$ and independent otherwise,
each right with probability $p$, the share of right votes has mean $p$ and variance
$p(1 - p)(c + (1 - c)/n)$, which is at least $c\,p(1 - p)$ for $0 \le p \le 1$ and $c \le 1$.**

Let $c$ and $p$ be real numbers and $n \ge 1$. Give a tuple $x$ of $n$ votes, each right or wrong,
the weight

$$w(x) = c\,\bigl(p\,[x \text{ all right}] + (1 - p)\,[x \text{ all wrong}]\bigr) + (1 - c)
\prod_{i=1}^{n} q(x_i),$$

where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise, and $q(x_i)$ is $p$ if the vote
$x_i$ is right and $1 - p$ if it is wrong. These weights form a law for $0 \le c \le 1$ and
$0 \le p \le 1$: with probability $c$ all votes are one common verdict, right with probability $p$,
and otherwise they are independent, each right with probability $p$. Means and variances are taken
with these weights: the mean of $f$ is $\sum_x w(x) f(x)$, and its variance is the mean of
$(f - \text{mean of } f)^2$. Let $S(x)$ be the share of right votes in $x$.

1. The mean of $S$ is $p$.
2. The variance of $S$ is $p(1 - p)(c + (1 - c)/n)$.
3. If $0 \le p \le 1$ and $c \le 1$, the variance of $S$ is at least $c\,p(1 - p)$.

Source: derived here. -/
theorem share_mean_variance {c p : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    expectation (juryLaw c p) (fun x : Fin n → Bool =>
      ((univ.filter fun i => x i = true).card : ℝ) / n) = p ∧
    variance (juryLaw c p) (fun x : Fin n → Bool =>
      ((univ.filter fun i => x i = true).card : ℝ) / n) = p * (1 - p) * (c + (1 - c) / n) ∧
    (0 ≤ p → p ≤ 1 → c ≤ 1 → c * (p * (1 - p)) ≤ variance (juryLaw c p)
      (fun x : Fin n → Bool => ((univ.filter fun i => x i = true).card : ℝ) / n)) := by
  -- the right votes
  set X : Fin n → (Fin n → Bool) → ℝ := fun i x => if x i = true then 1 else 0 with hX
  set w : Bool → ℝ := fun b => if b then p else 1 - p with hw
  have hw1 : ∑ b, w b = 1 := by simp [hw]
  have htot : ∑ x : Fin n → Bool, juryLaw c p x = 1 := by
    have h := sum_juryLaw_mul c p (n := n) (fun _ => 1)
    simp only [mul_one] at h
    rw [h, sum_indep]
    ring
  have hE : ∀ i, expectation (juryLaw c p) (X i) = p := by
    intro i
    have h := sum_juryLaw_mul c p (X i)
    have hind : ∑ x : Fin n → Bool, (∏ k, if x k then p else 1 - p) * X i x = p := by
      have := MathlibExt.Probability.FiniteProbability.expectation_pi_eval hw1 i
        (fun b => if b = true then (1 : ℝ) else 0)
      simpa [MathlibExt.Probability.FiniteProbability.expectation, hw, hX, Fintype.sum_bool]
        using this
    rw [MathlibExt.Probability.FiniteProbability.expectation, h, hind]
    simp [hX]
    ring
  have hE2 : ∀ i j, i ≠ j →
      expectation (juryLaw c p) (fun x => X i x * X j x) = c * p + (1 - c) * p ^ 2 := by
    intro i j hij
    have h := sum_juryLaw_mul c p (fun x => X i x * X j x)
    have hind : ∑ x : Fin n → Bool, (∏ k, if x k then p else 1 - p) * (X i x * X j x) =
        p ^ 2 := by
      have := MathlibExt.Probability.FiniteProbability.expectation_pi_eval_mul_eval hw1 hij
        (fun b => if b = true then (1 : ℝ) else 0) (fun b => if b = true then (1 : ℝ) else 0)
      simp only [MathlibExt.Probability.FiniteProbability.expectation, hw, hX, Fintype.sum_bool]
        at this ⊢
      rw [this]
      simp
      ring
    rw [MathlibExt.Probability.FiniteProbability.expectation, h, hind]
    simp [hX]
  have hvar : ∀ i, variance (juryLaw c p) (X i) = p * (1 - p) := by
    intro i
    rw [MathlibExt.Probability.FiniteProbability.variance_eq_sub htot]
    have hsq : (fun x => X i x ^ 2) = X i :=
      funext fun x => by simp only [hX]; split_ifs <;> norm_num
    rw [hsq, hE]
    ring
  have hcov : ∀ i j, i ≠ j → covariance (juryLaw c p) (X i) (X j) = c * (p * (1 - p)) := by
    intro i j hij
    rw [MathlibExt.Probability.FiniteProbability.covariance_eq_sub htot, hE2 i j hij, hE, hE]
    ring
  obtain ⟨-, hmeanv, -⟩ := variance_weighted_mean (juryLaw c p) X hvar hcov
  have hshare : (fun x : Fin n → Bool => ((univ.filter fun i => x i = true).card : ℝ) / n) =
      fun x => (∑ i, X i x) / n := funext fun x => by rw [card_filter_eq_sum]
  have hV : variance (juryLaw c p)
      (fun x : Fin n → Bool => ((univ.filter fun i => x i = true).card : ℝ) / n) =
      p * (1 - p) * (c + (1 - c) / n) := by
    rw [hshare, hmeanv hn]
    ring
  refine ⟨?_, hV, fun hp0 hp1 hc => ?_⟩
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hshare]
    have e : (fun x => (∑ i, X i x) / (n : ℝ)) = fun x => (1 / (n : ℝ)) * ∑ i, X i x :=
      funext fun x => by rw [div_eq_inv_mul, one_div]
    rw [e, MathlibExt.Probability.FiniteProbability.expectation_const_mul,
      MathlibExt.Probability.FiniteProbability.expectation_sum]
    simp only [hE, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [hV]
    have hq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ p * (1 - p) * ((1 - c) / n) := mul_nonneg hq (div_nonneg (by linarith) hn0.le)
    nlinarith

end MathlibExt.GameTheory.SocialChoice.CommonVerdictJury
