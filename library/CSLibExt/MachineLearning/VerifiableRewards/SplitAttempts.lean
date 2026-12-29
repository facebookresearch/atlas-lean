/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Splitting the attempts between strategies

A checker recognizes a right answer, and $N$ attempts can be shared between several strategies
(prompts, models, temperatures). The problem is drawn at random from a finite set, $x$ with
probability $P(x)$; one attempt of the strategy $a$ fails on the problem $x$ with probability
$q_a(x)$, and the attempts are independent given the problem. An allocation that makes $n_a$
attempts with each strategy then fails with probability $F(n) = \sum_x P(x) \prod_a q_a(x)^{n_a}$.
Should all the attempts go to the best strategy?

* **Splitting.** If $2k = n + m$ then $F(k)^2 \le F(n) F(m)$. For instance, $N$ attempts with each
  of two strategies fail with probability at most the geometric mean of the failure probabilities
  of $2N$ attempts with the first and of $2N$ attempts with the second, hence never more than the
  worse of the two.
* **Diminishing returns.** Additional attempts help no more when the planned counts increase
  componentwise: $F(m) - F(m + k) \le F(n) - F(n + k)$ for $n \le m$.
* **One attempt at a time.** Giving one attempt at a time to a strategy that lowers the failure
  probability most yields, after $N \ge 1$ more attempts, at least $1 - (1 - 1/N)^N \ge 1 - 1/e$
  times the success probability of the best allocation of $N$ attempts. The failure probabilities
  must be known; nothing is claimed for estimated ones.
* **When splitting is useless or essential.** With one problem, a best allocation gives all the
  attempts to one strategy, one of least failure probability. With two equally likely problems and
  two strategies, each solving its own problem surely and always failing on the other, one attempt
  of each never fails, while any positive number of attempts of one strategy fails half of the time.

The splitting, diminishing returns and one-problem inequalities are proved for the sum $F$ with
weights $P \ge 0$ whose sum need not be $1$. The splitting and one-problem inequalities also allow
numbers $q_a(x) \ge 0$ larger than $1$. The sum $F(n)$ is a probability when $P \ge 0$, $\sum_x
P(x) = 1$ and $0 \le q_a(x) \le 1$.

## Main statements

* `failureProb_sq_le_mul`: the failure probability at an integer midpoint of two allocations is at
  most the geometric mean of their failure probabilities.
* `failureProb_sub_antitone`: diminishing returns.
* `greedy_failureProb`: one attempt at a time.
* `failureProb_unique`: with one problem, all the attempts to one strategy.

## Proof

* **Splitting.** The Cauchy–Schwarz inequality, since
  $(P \prod_a q_a^{k_a})^2 = (P \prod_a q_a^{n_a}) (P \prod_a q_a^{m_a})$.
* **Diminishing returns.**
  $F(n) - F(n + k) = \sum_x P(x) \prod_a q_a(x)^{n_a} (1 - \prod_a q_a(x)^{k_a})$, and the products
  decrease with $n$.
* **One attempt at a time.** For every allocation $g$ and every allocation $n$ of at most $N$
  attempts, $F(g) - F(n) \le F(g) - F(g + n) \le \sum_a n_a (F(g) - F(g + e_a))$, since $1 - \prod_a
  q_a^{n_a} \le \sum_a n_a (1 - q_a)$, and this is at most $N$ times the largest decrease of one
  attempt. For $N \ge 1$, this gives $F(g_{t+1}) - F(n) \le (1 - 1/N)(F(g_t) - F(n))$, and $(1 -
  1/N)^N \le 1/e$. The case $N = 0$ is direct.
* **One problem.** $\prod_a q_a^{n_a} \ge q^{\sum_a n_a}$ for the least failure probability $q$.

## References

* C. P. Gomes and B. Selman, *Algorithm Portfolios*, Artificial Intelligence 126, 2001 (not read;
  unverified).
* G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, *An analysis of approximations for maximizing
  submodular set functions—I*, Mathematical Programming 14, 1978 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.SplitAttempts

variable {X A : Type*} [Fintype X] [Fintype A]

/-- **Failure probability of an allocation of attempts among strategies.** Let $X$ be a finite set
of problems with weights $P(x)$, $A$ a finite set of strategies with numbers $q_a(x)$, and $n$ an
allocation of $n_a \in \mathbb{N}$ attempts to each strategy $a$. Then $F(n) = \sum_x P(x) \prod_a
q_a(x)^{n_a}$; when $P$ is a probability vector and $q_a(x) \in [0, 1]$ is the probability that one
attempt of $a$ fails on $x$, the attempts being independent given the problem, it is the probability
that all the attempts fail.

Source: introduced here. -/
def failureProb (P : X → ℝ) (q : A → X → ℝ) (n : A → ℕ) : ℝ :=
  ∑ x, P x * ∏ a, q a x ^ n a

open Classical in
/-- **One more attempt of a strategy.** For an allocation $n$ of $n_b \in \mathbb{N}$ attempts to
each strategy $b$ and a strategy $a$, the allocation $n + e_a$ has one more attempt of $a$ and the
same number of attempts of every other strategy.

Source: introduced here as notation. -/
noncomputable def addAttempt (n : A → ℕ) (a : A) : A → ℕ :=
  n + Pi.single a 1

/-! ### Products of failure probabilities -/

omit [Fintype X] in
-- The product over the strategies for the allocation `n + k`.
private theorem prod_pow_add (q : A → X → ℝ) (n k : A → ℕ) (x : X) :
    ∏ a, q a x ^ (n + k) a = (∏ a, q a x ^ n a) * ∏ a, q a x ^ k a := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Pi.add_apply, pow_add]

omit [Fintype X] in
-- The product over the strategies for one more attempt of `a`.
private theorem prod_pow_addAttempt (q : A → X → ℝ) (n : A → ℕ) (a : A) (x : X) :
    ∏ b, q b x ^ addAttempt n a b = (∏ b, q b x ^ n b) * q a x := by
  classical
  rw [addAttempt, prod_pow_add]
  congr 1
  rw [Finset.prod_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

omit [Fintype X] in
-- The product is in `[0, 1]`.
private theorem prod_pow_mem {q : A → X → ℝ} (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ a x, q a x ≤ 1)
    (n : A → ℕ) (x : X) : 0 ≤ ∏ a, q a x ^ n a ∧ ∏ a, q a x ^ n a ≤ 1 :=
  ⟨Finset.prod_nonneg fun a _ ↦ pow_nonneg (hq0 a x) _,
    Finset.prod_le_one₀ (fun a _ ↦ pow_nonneg (hq0 a x) _)
      fun a _ ↦ pow_le_one₀ (hq0 a x) (hq1 a x)⟩

omit [Fintype X] in
-- More attempts give a smaller product.
private theorem prod_pow_antitone {q : A → X → ℝ} (hq0 : ∀ a x, 0 ≤ q a x)
    (hq1 : ∀ a x, q a x ≤ 1) {n m : A → ℕ} (hnm : n ≤ m) (x : X) :
    ∏ a, q a x ^ m a ≤ ∏ a, q a x ^ n a :=
  Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (hq0 a x) _)
    fun a _ ↦ pow_le_pow_of_le_one (hq0 a x) (hq1 a x) (hnm a)

-- `1 - ∏ y ≤ ∑ (1 - y)` for numbers in `[0, 1]`.
private theorem one_sub_prod_le {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hy1 : ∀ i, y i ≤ 1) : 1 - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (1 - y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    have hp0 : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i _ ↦ hy0 i
    have hp1 : ∏ i ∈ s, y i ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ hy0 i) fun i _ ↦ hy1 i
    nlinarith [hy0 b, hy1 b]

omit [Fintype X] in
-- `1 - ∏_a q_a ^ {n_a} ≤ ∑_a n_a (1 - q_a)` for `q` in `[0, 1]`.
private theorem one_sub_prod_pow_le {q : A → X → ℝ} (hq0 : ∀ a x, 0 ≤ q a x)
    (hq1 : ∀ a x, q a x ≤ 1) (n : A → ℕ) (x : X) :
    1 - ∏ a, q a x ^ n a ≤ ∑ a, (n a : ℝ) * (1 - q a x) := by
  refine (one_sub_prod_le univ (fun a ↦ pow_nonneg (hq0 a x) _)
    fun a ↦ pow_le_one₀ (hq0 a x) (hq1 a x)).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have h := one_add_mul_le_pow (a := q a x - 1) (by linarith [hq0 a x]) (n a)
  rw [add_sub_cancel] at h
  linarith

/-! ### Differences of failure probabilities -/

omit [Fintype A] in
-- The decrease of the failure probability when the allocation `k` is added.
private theorem failureProb_sub_add [Fintype A] (P : X → ℝ) (q : A → X → ℝ) (n k : A → ℕ) :
    failureProb P q n - failureProb P q (n + k) =
      ∑ x, P x * (∏ a, q a x ^ n a) * (1 - ∏ a, q a x ^ k a) := by
  rw [failureProb, failureProb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [prod_pow_add]; ring

-- The decrease of the failure probability with one more attempt of `a`.
private theorem failureProb_sub_addAttempt (P : X → ℝ) (q : A → X → ℝ) (n : A → ℕ) (a : A) :
    failureProb P q n - failureProb P q (addAttempt n a) =
      ∑ x, P x * (∏ b, q b x ^ n b) * (1 - q a x) := by
  rw [failureProb, failureProb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [prod_pow_addAttempt]; ring

-- One more attempt does not increase the failure probability.
private theorem failureProb_addAttempt_le {P : X → ℝ} {q : A → X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ a x, q a x ≤ 1) (n : A → ℕ) (a : A) :
    failureProb P q (addAttempt n a) ≤ failureProb P q n := by
  have h := failureProb_sub_addAttempt P q n a
  have h0 : 0 ≤ ∑ x, P x * (∏ b, q b x ^ n b) * (1 - q a x) := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg (hP x) (prod_pow_mem hq0 hq1 n x).1) (by linarith [hq1 a x])
  linarith

/-! ### The theorems -/

/-- **For nonnegative weights and factors, the failure sum at an integer midpoint of two allocations
is at most the geometric mean of their failure sums.** Let $X$ be a finite set of problems with
weights $P(x) \ge 0$ and $A$ a finite set of strategies with numbers $q_a(x) \ge 0$. An allocation
$n$ makes $n_a$ attempts with each strategy $a$; let $F(n) = \sum_x P(x) \prod_a q_a(x)^{n_a}$. When
$\sum_x P(x) = 1$ and $q_a(x) \le 1$, this is the probability that the allocation fails: the problem
$x$ is drawn with probability $P(x)$, one attempt of the strategy $a$ fails on it with probability
$q_a(x)$, and the attempts are independent given the problem. Let $k$, $n$, $m$ be allocations with
$2k_a = n_a + m_a$ for every strategy $a$. Then:

1. $F(k)^2 \le F(n) F(m)$;
2. $F(k) \le \max(F(n), F(m))$.

For instance, $N$ attempts with each of two strategies fail with probability at most the geometric
mean of the failure probabilities of $2N$ attempts with the first and of $2N$ attempts with the
second, hence never more than the worse of the two.

Source: derived here. Running several algorithms side by side, as a portfolio, is the subject of C.
P. Gomes and B. Selman, *Algorithm Portfolios*, Artificial Intelligence 126, 2001 (not read;
unverified). -/
theorem failureProb_sq_le_mul (P : X → ℝ) (q : A → X → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hq : ∀ a x, 0 ≤ q a x) {k n m : A → ℕ} (h : ∀ a, 2 * k a = n a + m a) :
    failureProb P q k ^ 2 ≤ failureProb P q n * failureProb P q m ∧
    failureProb P q k ≤ max (failureProb P q n) (failureProb P q m) := by
  have hterm : ∀ (l : A → ℕ) (x : X), 0 ≤ P x * ∏ a, q a x ^ l a := fun l x ↦
    mul_nonneg (hP x) (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hq a x) _)
  have hnn : ∀ l : A → ℕ, 0 ≤ failureProb P q l := fun l ↦
    Finset.sum_nonneg fun x _ ↦ hterm l x
  have h1 : failureProb P q k ^ 2 ≤ failureProb P q n * failureProb P q m := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ ↦ hterm n x)
      (fun x _ ↦ hterm m x) fun x _ ↦ le_of_eq ?_
    have hprod : ∏ a, (q a x ^ k a) ^ 2 = (∏ a, q a x ^ n a) * ∏ a, q a x ^ m a := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ by rw [← pow_mul, ← pow_add, mul_comm, h a]
    rw [mul_pow, ← Finset.prod_pow, hprod]
    ring
  refine ⟨h1, ?_⟩
  have hM : 0 ≤ max (failureProb P q n) (failureProb P q m) := le_max_of_le_left (hnn n)
  have hmax : failureProb P q n * failureProb P q m ≤
      max (failureProb P q n) (failureProb P q m) ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (hnn m) hM
  nlinarith [hnn k]

/-- **With nonnegative weights and failure probabilities in $[0,1]$, increasing the planned attempt
counts componentwise cannot increase the gain from a fixed additional allocation.** Let $X$ be a
finite set of problems with weights $P(x) \ge 0$ and $A$ a finite set of strategies with numbers $0
\le q_a(x) \le 1$. An allocation $n$ makes $n_a$ attempts with each strategy $a$; let $F(n) = \sum_x
P(x) \prod_a q_a(x)^{n_a}$. When $\sum_x P(x) = 1$, this is the probability that the allocation
fails: the problem $x$ is drawn with probability $P(x)$, one attempt of the strategy $a$ fails on it
with probability $q_a(x)$, and the attempts are independent given the problem. Let $n \le m$ and $k$
be allocations. Then:

1. $F(m + k) \le F(m)$;
2. $F(m) - F(m + k) \le F(n) - F(n + k)$.

Source: derived here. Running several algorithms side by side, as a portfolio, is the subject of C.
P. Gomes and B. Selman, *Algorithm Portfolios*, Artificial Intelligence 126, 2001 (not read;
unverified). -/
theorem failureProb_sub_antitone (P : X → ℝ) (q : A → X → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ a x, q a x ≤ 1) {n m : A → ℕ} (hnm : n ≤ m)
    (k : A → ℕ) :
    0 ≤ failureProb P q m - failureProb P q (m + k) ∧
    failureProb P q m - failureProb P q (m + k) ≤ failureProb P q n - failureProb P q (n + k) := by
  rw [failureProb_sub_add, failureProb_sub_add]
  have hk : ∀ x, 0 ≤ 1 - ∏ a, q a x ^ k a := fun x ↦ by linarith [(prod_pow_mem hq0 hq1 k x).2]
  refine ⟨Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg (hP x) (prod_pow_mem hq0 hq1 m x).1) (hk x),
    Finset.sum_le_sum fun x _ ↦ ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_pow_antitone hq0 hq1 hnm x) (hP x)) (hk x)

/-- **For attempts independent given the problem, greedy allocation achieves at least $1 - 1/e$
times the best success probability for the same budget.** Let $X$ be a finite set of problems, drawn
with probabilities $P(x) \ge 0$, and $A$ a finite set of strategies; one attempt of the strategy $a$
fails on the problem $x$ with probability $q_a(x)$, and the attempts are independent given the
problem. An allocation $n$ makes $n_a$ attempts with each strategy $a$; it fails with probability
$F(n) = \sum_x P(x) \prod_a q_a(x)^{n_a}$. Assume $0 \le q_a(x) \le 1$ and $\sum_x P(x) = 1$. Let
$g_0$ be any allocation, for instance no attempt, and $g_1, g_2, \dots$ allocations such that each
$g_{t+1}$ is $g_t$ with one more attempt of a strategy $a$ that lowers the failure probability most:
$F(g_{t+1}) \le F(g_t + e_b)$ for every strategy $b$, where $e_b$ is one attempt of $b$. Then for
every $N \ge 0$ and every allocation $n$ of at most $N$ attempts:

1. $1 - F(g_N) \ge (1 - (1 - 1/N)^N) (1 - F(n))$, where $1/0 = 0$;
2. $1 - F(g_N) \ge (1 - 1/e) (1 - F(n))$.

So, for $N \ge 1$, $N$ more attempts, each given to a strategy that lowers the failure probability
most, give at least $1 - 1/e$ times the success probability of the best allocation of $N$ attempts.

Source: the guarantee $1 - (1 - 1/N)^N$ of the greedy algorithm for maximizing a monotone submodular
set function with value zero at the empty set under a cardinality bound $N \ge 1$ is due to G. L.
Nemhauser, L. A. Wolsey and M. L. Fisher, *An analysis of approximations for maximizing submodular
set functions—I*, Mathematical Programming 14, 1978 (not read; unverified); items 1 and 2 are its
analogue for allocations with repeated attempts, whose success probability has diminishing returns.
Running several algorithms side by side, as a portfolio, is the subject of C. P. Gomes and B.
Selman, *Algorithm Portfolios*, Artificial Intelligence 126, 2001 (not read; unverified). Derived
here: this form and the proof. -/
theorem greedy_failureProb (P : X → ℝ) (q : A → X → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ a x, q a x ≤ 1) (g : ℕ → A → ℕ)
    (hg : ∀ t, ∃ a, g (t + 1) = addAttempt (g t) a ∧
      ∀ b, failureProb P q (g (t + 1)) ≤ failureProb P q (addAttempt (g t) b))
    (N : ℕ) (n : A → ℕ) (hn : ∑ a, n a ≤ N) :
    (1 - (1 - 1 / (N : ℝ)) ^ N) * (1 - failureProb P q n) ≤ 1 - failureProb P q (g N) ∧
    (1 - Real.exp (-1)) * (1 - failureProb P q n) ≤ 1 - failureProb P q (g N) := by
  set F := failureProb P q with hF
  have hanti : ∀ l k : A → ℕ, F (l + k) ≤ F l := fun l k ↦ by
    have := (failureProb_sub_antitone P q hP0 hq0 hq1 (le_refl l) k).1
    linarith
  have hF0 : F 0 = 1 := by simp [hF, failureProb, hP1]
  have hF1 : ∀ l, F l ≤ 1 := fun l ↦ by
    have := hanti 0 l
    rw [zero_add] at this
    linarith
  -- the decrease after adding `n` is at most the sum of the decreases of its attempts
  have hkey : ∀ l : A → ℕ, F l - F n ≤ ∑ a, (n a : ℝ) * (F l - F (addAttempt l a)) := by
    intro l
    have h1 : F (l + n) ≤ F n := by
      rw [add_comm]
      exact hanti n l
    have h2 : F l - F (l + n) ≤ ∑ a, (n a : ℝ) * (F l - F (addAttempt l a)) := by
      rw [hF, failureProb_sub_add]
      simp only [failureProb_sub_addAttempt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hc : 0 ≤ P x * ∏ b, q b x ^ l b := mul_nonneg (hP0 x) (prod_pow_mem hq0 hq1 l x).1
      calc P x * (∏ b, q b x ^ l b) * (1 - ∏ a, q a x ^ n a)
          ≤ P x * (∏ b, q b x ^ l b) * ∑ a, (n a : ℝ) * (1 - q a x) :=
            mul_le_mul_of_nonneg_left (one_sub_prod_pow_le hq0 hq1 n x) hc
        _ = ∑ a, (n a : ℝ) * (P x * (∏ b, q b x ^ l b) * (1 - q a x)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  -- one greedy step
  have hstep : ∀ t, F (g t) - F n ≤ N * (F (g t) - F (g (t + 1))) := by
    intro t
    obtain ⟨a, ha, hmin⟩ := hg t
    have hM : 0 ≤ F (g t) - F (g (t + 1)) := by
      rw [ha]
      linarith [failureProb_addAttempt_le hP0 hq0 hq1 (g t) a]
    calc F (g t) - F n ≤ ∑ b, (n b : ℝ) * (F (g t) - F (addAttempt (g t) b)) := hkey (g t)
      _ ≤ ∑ b, (n b : ℝ) * (F (g t) - F (g (t + 1))) :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (by linarith [hmin b]) (Nat.cast_nonneg _)
      _ = ((∑ b, n b : ℕ) : ℝ) * (F (g t) - F (g (t + 1))) := by
          rw [← Finset.sum_mul]
          push_cast
          rfl
      _ ≤ N * (F (g t) - F (g (t + 1))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hn0 : n = 0 := funext fun a ↦ by
      have := Finset.single_le_sum (fun b _ ↦ Nat.zero_le (n b)) (mem_univ a)
      simp only [Pi.zero_apply]
      omega
    subst hn0
    rw [hF0]
    constructor <;> linarith [hF1 (g 0)]
  · set c := 1 - 1 / (N : ℝ) with hc
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hc0 : 0 ≤ c := by
      rw [hc, sub_nonneg, div_le_one hNpos]
      exact hNr
    have hrec : ∀ t, F (g (t + 1)) - F n ≤ c * (F (g t) - F n) := by
      intro t
      have h' : (F (g t) - F n) / N ≤ F (g t) - F (g (t + 1)) := by
        rw [div_le_iff₀ hNpos]
        linarith [hstep t]
      have e : c * (F (g t) - F n) = (F (g t) - F n) - (F (g t) - F n) / N := by
        rw [hc]
        ring
      linarith
    have hiter : ∀ t, F (g t) - F n ≤ c ^ t * (F (g 0) - F n) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        calc F (g (t + 1)) - F n ≤ c * (F (g t) - F n) := hrec t
          _ ≤ c * (c ^ t * (F (g 0) - F n)) := mul_le_mul_of_nonneg_left ih hc0
          _ = c ^ (t + 1) * (F (g 0) - F n) := by ring
    have hD0 : F (g 0) - F n ≤ 1 - F n := by linarith [hF1 (g 0)]
    have hfin : F (g N) - F n ≤ c ^ N * (1 - F n) :=
      (hiter N).trans (mul_le_mul_of_nonneg_left hD0 (pow_nonneg hc0 N))
    have item1 : (1 - c ^ N) * (1 - F n) ≤ 1 - F (g N) := by
      have e : (1 - c ^ N) * (1 - F n) = (1 - F n) - c ^ N * (1 - F n) := by ring
      linarith
    have hcN : c ^ N ≤ Real.exp (-1) := by
      have h1 : c ≤ Real.exp (-(1 / N)) := by
        have := Real.add_one_le_exp (-(1 / (N : ℝ)))
        rw [hc]
        linarith
      calc c ^ N ≤ Real.exp (-(1 / N)) ^ N := pow_le_pow_left₀ hc0 h1 N
        _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
    refine ⟨item1, ?_⟩
    have hFn : 0 ≤ 1 - F n := by linarith [hF1 n]
    calc (1 - Real.exp (-1)) * (1 - F n) ≤ (1 - c ^ N) * (1 - F n) :=
          mul_le_mul_of_nonneg_right (by linarith) hFn
      _ ≤ 1 - F (g N) := item1

/-- **With one problem, assigning a fixed number of independent attempts to a strategy of least
failure probability is optimal.** Let $A$ be a finite set of strategies with numbers $q_b \ge 0$,
and let $P \ge 0$ be the weight of a single problem. An allocation $n$ makes $n_b$ attempts with
each strategy $b$; let $F(n) = P \prod_b q_b^{n_b}$. When $P = 1$ and $q_b \le 1$, this is the
probability that the allocation fails: one attempt of the strategy $b$ fails with probability $q_b$,
and the attempts are independent. Let $a$ be a strategy with $0 \le q_a \le q_b$ for every $b$.
Then:

1. $F(n) \ge P q_a^{N}$ for every allocation $n$ of $N = \sum_b n_b$ attempts;
2. $F(n) = P q_a^{N}$ when all the attempts of $n$ go to $a$.

Source: derived here. Running several algorithms side by side, as a portfolio, is the subject of C.
P. Gomes and B. Selman, *Algorithm Portfolios*, Artificial Intelligence 126, 2001 (not read;
unverified). -/
theorem failureProb_unique [Unique X] (P : X → ℝ) (q : A → X → ℝ) (hP : 0 ≤ P default) {a : A}
    (hqa : 0 ≤ q a default) (ha : ∀ b, q a default ≤ q b default) :
    (∀ n : A → ℕ, P default * q a default ^ (∑ b, n b) ≤ failureProb P q n) ∧
    ∀ n : A → ℕ, (∀ b ≠ a, n b = 0) →
      failureProb P q n = P default * q a default ^ (∑ b, n b) := by
  have hF : ∀ n, failureProb P q n = P default * ∏ b, q b default ^ n b := fun n ↦ by
    rw [failureProb, Fintype.sum_unique]
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [hF, ← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun b _ ↦ pow_nonneg hqa _)
      fun b _ ↦ pow_le_pow_left₀ hqa (ha b) _) hP
  · rw [hF, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hb : b = a
    · rw [hb]
    · rw [hn b hb, pow_zero, pow_zero]

end Cslib.MachineLearning.VerifiableRewards.SplitAttempts
