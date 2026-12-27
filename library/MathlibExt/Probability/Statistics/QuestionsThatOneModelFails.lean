/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Analysis.MonotonePowerSumInequalities

/-!
# Questions kept because one model fails them

A hard benchmark is often built by keeping the questions that a strong model answers wrong. How
does this choice change the comparison of this model with another one?

Finitely many questions $x$ have weights $w(x) \ge 0$. A model $A$ answers $x$ right with
probability $a(x) \in [0, 1]$ at every attempt, independently. It tries every question $k$ times,
and a question is kept when the $k$ attempts all fail, which has probability $(1 - a(x))^k$. For a
model right on $x$ with probability $m(x) \in [0, 1]$ at a new attempt, let
$$S_k(m) = \frac{\sum_x w(x) (1 - a(x))^k m(x)}{\sum_x w(x) (1 - a(x))^k}.$$
When the kept weight $\sum_x w(x)(1 - a(x))^k$ is positive, $S_k(m)$ is the probability that this
model is right at a new attempt on a question drawn with probability proportional to $w$, given that
the $k$ attempts of $A$ on this question all failed, the new attempt being independent of these $k$
attempts given the question. It need not equal the expected mean over a randomly retained finite set
of questions: for two questions of equal weight, $a = (1/2, 0)$, $m = (1, 0)$ and $k = 1$, each
question being kept independently with probability $1 - a(x)$, $S_1(m) = 1/3$, while the expected
mean of $m$ over the kept questions is $1/4$. Below, $\mathbb E$, $\mathrm{Cov}$ and $\mathrm{Var}$
are taken under the weights $w$.

* `keptScore`: the weighted quotient $S_k(m)$, a quotient by $0$ being read as $0$ and $0^0$ as
  $1$.
* `keptScore_sub_eq_covariance_div`: for weights of sum one and a nonzero kept weight $D$,
  $S_k(m) - S_0(m) = \mathrm{Cov}(m, (1 - a)^k)/D$; a model whose success probability has
  covariance $0$ with $(1 - a)^k$ keeps $S_0(m)$, a constant one in particular.
* `one_failure`: for weights of sum one and $\mu = \mathbb E a \ne 1$,
  $S_1(m) = S_0(m) - \mathrm{Cov}(m, a)/(1 - \mu)$, and for two models the change of
  $S(b) - S(a)$ from $k = 0$ to $k = 1$ is $(\mathrm{Var}(a) - \mathrm{Cov}(a, b))/(1 - \mu)$; for
  $\mu < 1$ the model $B$ gains on $A$ exactly when $\mathrm{Cov}(a, b) < \mathrm{Var}(a)$.
* `keptScore_self_le`: for $w \ge 0$ and $0 \le a \le 1$, $S_k(a) \le S_0(a)$ for every $k$; for
  weights of sum one and $\mu < 1$, $S_1(a) = S_0(a)$ exactly when $a$ is the same on all
  questions of positive weight.
* `exists_order_reversal`: for all $0 < \beta < \mu < 1$ there are two questions, weights of sum
  one and success probabilities of $A$ in $[0, 1]$ with mean $\mu$ such that $S_0(a) > \beta$ and
  $S_k(a) < \beta$ for every $k \ge 1$, while a model with constant success probability $\beta$
  has $S_0 = S_k = \beta$.
* `keptScore_reweight`: if $a(x) \ne 1$ whenever $w(x) \ne 0$, multiplying the weights
  $w(1 - a)^k$ by $1/(1 - a)^k$ and normalizing gives back $S_0(m)$; if $a(x_0) = 1$ and
  $k \ge 1$, adding $c$ to $m(x_0)$ leaves every sum over the questions with the weights
  $w(1 - a)^k$ and the same fixed multipliers unchanged and adds $c\,w(x_0)$ to $\sum_x w(x) m(x)$.

**Reading.** Let the weights be nonnegative of sum one and let $\mu < 1$. Weighting the questions by
the failures of $A$ does not raise $S_k(a)$ above $S_0(a)$, and lowers it after one failure as soon
as $a$ differs between questions of positive weight; after one failure another model gains on $A$
exactly when the covariance of their success probabilities is below the variance of $a$, and a model
with the same success probability on every question keeps it and can pass $A$. With equal weights,
the mean of the success probabilities over a subset chosen uniformly among all subsets of a fixed
size $r$, from $1$ to the number of questions, has the original mean as expectation (not
formalized). On every kept question the $k \ge 1$ attempts of $A$ used by the filter failed by
definition; $S_k(a)$ is about a new attempt.

Not claimed: that every such benchmark reverses the order, estimates from finitely many sampled
questions, and dependent attempts.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace MathlibExt.Probability.Statistics.QuestionsThatOneModelFails

variable {ι : Type*} [Fintype ι]

/-- **Success probability weighted by the probability of $k$ independent screening failures.** For
real functions $w$, $a$ and $m$ on a finite set of questions and $k \in \mathbb N$,
$$S_k(m) = \frac{\sum_x w(x) (1 - a(x))^k m(x)}{\sum_x w(x) (1 - a(x))^k},$$
with $0^0 = 1$ and a quotient by $0$ read as $0$. For weights $w \ge 0$, success probabilities
$a(x)$ of a first model and $m(x)$ of a second one in $[0, 1]$, and a positive kept weight
$\sum_x w(x)(1 - a(x))^k$, it is the probability that the second model is right at a new attempt on
a question drawn with probability proportional to $w$, given that $k$ attempts of the first model on
this question all failed, the $k + 1$ attempts being mutually independent given the question. It
need not equal the expected mean of $m$ over a randomly retained finite set of questions: for two
questions of equal weight, $a = (1/2, 0)$, $m = (1, 0)$ and $k = 1$, each question being kept
independently with probability $1 - a(x)$, $S_1(m) = 1/3$, while the expected mean of $m$ over the
kept questions is $1/4$.

Source: introduced here. -/
noncomputable def keptScore (w a m : ι → ℝ) (k : ℕ) : ℝ :=
  (∑ x, w x * (1 - a x) ^ k * m x) / ∑ x, w x * (1 - a x) ^ k

-- The score at `k = 0` is the weighted mean, for weights of sum one.
private theorem keptScore_zero {w : ι → ℝ} (hw : ∑ x, w x = 1) (a m : ι → ℝ) :
    keptScore w a m 0 = ∑ x, w x * m x := by
  simp [keptScore, hw]

/-- **For real weights $w$ of sum one on finitely many questions and a nonzero kept weight
$D = \sum_x w(x)(1 - a(x))^k$, the quotient $S_k(m) = \sum_x w(x)(1 - a(x))^k m(x)/D$ minus
$S_0(m) = \sum_x w(x) m(x)$ is the covariance of $m$ and $(1 - a)^k$ under $w$ divided by $D$; it is
$0$ when this covariance is $0$, and $S_k = S_0 = \beta$ for the constant function $m = \beta$.**
Let $w$, $a$ and $m$ be real functions on a finite set of questions with $\sum_x w(x) = 1$, let
$k \in \mathbb N$, $D = \sum_x w(x)(1 - a(x))^k \ne 0$,
$S_j(m) = \sum_x w(x)(1 - a(x))^j m(x) / \sum_x w(x)(1 - a(x))^j$ for $j \in \{0, k\}$, and for real
functions $f$ and $g$ let $\mathbb E f = \sum_x w(x) f(x)$ and
$\mathrm{Cov}(f, g) = \mathbb E[(f - \mathbb E f)(g - \mathbb E g)]$. Then:

1. $S_k(m) - S_0(m) = \mathrm{Cov}(m, (1 - a)^k)/D$;
2. if $\mathrm{Cov}(m, (1 - a)^k) = 0$, then $S_k(m) = S_0(m)$;
3. for every real $\beta$, the constant function $\beta$ has $S_k(\beta) = S_0(\beta) = \beta$.

For nonnegative weights and success probabilities $a, m$ with values in $[0, 1]$, draw a question
proportionally to $w$. Conditionally on the question $x$, let $k$ screening attempts and a fresh
attempt be mutually independent, with success probabilities $a(x)$ and $m(x)$ respectively. Then
$S_k(m)$ is the probability of success on the fresh attempt given that all $k$ screening attempts
failed.

Source: derived here. -/
theorem keptScore_sub_eq_covariance_div {w : ι → ℝ} (hw : ∑ x, w x = 1) (a m : ι → ℝ) (k : ℕ)
    (hD : ∑ x, w x * (1 - a x) ^ k ≠ 0) :
    keptScore w a m k - keptScore w a m 0 =
        covariance w m (fun x ↦ (1 - a x) ^ k) / ∑ x, w x * (1 - a x) ^ k ∧
    (covariance w m (fun x ↦ (1 - a x) ^ k) = 0 → keptScore w a m k = keptScore w a m 0) ∧
    ∀ β : ℝ, keptScore w a (fun _ ↦ β) k = β ∧ keptScore w a (fun _ ↦ β) 0 = β := by
  have hT : ∀ m : ι → ℝ, keptScore w a m k - keptScore w a m 0 =
      covariance w m (fun x ↦ (1 - a x) ^ k) / ∑ x, w x * (1 - a x) ^ k := by
    intro m
    have hcov : covariance w m (fun x ↦ (1 - a x) ^ k) =
        ∑ x, w x * (1 - a x) ^ k * m x - (∑ x, w x * m x) * ∑ x, w x * (1 - a x) ^ k := by
      rw [covariance_eq_sub hw]
      simp only [expectation]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcov, keptScore_zero hw]
    unfold keptScore
    field_simp
  refine ⟨hT m, fun hc ↦ ?_, fun β ↦ ⟨?_, ?_⟩⟩
  · have h := hT m
    rw [hc, zero_div] at h
    exact sub_eq_zero.1 h
  · unfold keptScore
    rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hD]
  · rw [keptScore_zero hw, ← Finset.sum_mul, hw, one_mul]

/-- **For real weights $w$ of sum one on finitely many questions and $\mu = \sum_x w(x) a(x) \ne 1$,
let $S_k(m) = \sum_x w (1 - a)^k m/\sum_x w (1 - a)^k$: from $k = 0$ to $k = 1$, $S(m)$ changes by
minus the covariance of $m$ and $a$ divided by $1 - \mu$, and $S(b) - S(a)$ changes by the variance
of $a$ minus the covariance of $a$ and $b$, divided by $1 - \mu$; for $\mu < 1$ the second change is
positive exactly when this covariance is below this variance.** Let $w$, $a$, $b$ and $m$ be real
functions on a finite set of questions with $\sum_x w(x) = 1$ and $\mu = \sum_x w(x) a(x) \ne 1$,
let $S_j(m) = \sum_x w(x)(1 - a(x))^j m(x) / \sum_x w(x)(1 - a(x))^j$ for $j \in \{0, 1\}$, and for
real functions $f$ and $g$ let $\mathbb E f = \sum_x w(x) f(x)$,
$\mathrm{Cov}(f, g) = \mathbb E[(f - \mathbb E f)(g - \mathbb E g)]$ and
$\mathrm{Var}(f) = \mathrm{Cov}(f, f)$. Then:

1. $S_1(m) = S_0(m) - \mathrm{Cov}(m, a)/(1 - \mu)$;
2. $(S_1(b) - S_1(a)) - (S_0(b) - S_0(a)) = (\mathrm{Var}(a) - \mathrm{Cov}(a, b))/(1 - \mu)$;
3. if $\mu < 1$, then $S_0(b) - S_0(a) < S_1(b) - S_1(a)$ if and only if
   $\mathrm{Cov}(a, b) < \mathrm{Var}(a)$.

For nonnegative weights and success probabilities $a, b, m$ with values in $[0, 1]$, draw a question
proportionally to $w$. Conditionally on the question $x$, let one screening attempt and a fresh
attempt be independent, with success probabilities $a(x)$ and $m(x)$ respectively. Then, for
$\mu < 1$, $S_1(m)$ is the probability of success on the fresh attempt given that the screening
attempt failed, and the same holds with $b$ or $a$ in place of $m$.

Source: derived here. -/
theorem one_failure {w : ι → ℝ} (hw : ∑ x, w x = 1) (a : ι → ℝ) (hμ : ∑ x, w x * a x ≠ 1) :
    (∀ m : ι → ℝ, keptScore w a m 1 =
      keptScore w a m 0 - covariance w m a / (1 - ∑ x, w x * a x)) ∧
    (∀ b : ι → ℝ, (keptScore w a b 1 - keptScore w a a 1) -
        (keptScore w a b 0 - keptScore w a a 0) =
      (variance w a - covariance w a b) / (1 - ∑ x, w x * a x)) ∧
    (∑ x, w x * a x < 1 → ∀ b : ι → ℝ,
      (keptScore w a b 0 - keptScore w a a 0 < keptScore w a b 1 - keptScore w a a 1 ↔
        covariance w a b < variance w a)) := by
  have hD : ∑ x, w x * (1 - a x) ^ 1 = 1 - ∑ x, w x * a x := by
    have : ∑ x, w x * (1 - a x) ^ 1 = ∑ x, w x - ∑ x, w x * a x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this, hw]
  have hD0 : ∑ x, w x * (1 - a x) ^ 1 ≠ 0 := by
    rw [hD]
    exact sub_ne_zero.2 (Ne.symm hμ)
  have hneg : ∀ m : ι → ℝ, covariance w m (fun x ↦ (1 - a x) ^ 1) = -covariance w m a := by
    intro m
    rw [covariance_eq_sub hw, covariance_eq_sub hw]
    simp only [expectation, pow_one]
    have e1 : ∑ x, w x * (1 - a x) = 1 - ∑ x, w x * a x := by
      simpa only [pow_one] using hD
    have e2 : ∑ x, w x * (m x * (1 - a x)) = ∑ x, w x * m x - ∑ x, w x * (m x * a x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [e1, e2]
    ring
  have h1 : ∀ m : ι → ℝ, keptScore w a m 1 =
      keptScore w a m 0 - covariance w m a / (1 - ∑ x, w x * a x) := by
    intro m
    have h := (keptScore_sub_eq_covariance_div hw a m 1 hD0).1
    rw [hneg, hD] at h
    rw [neg_div] at h
    linarith
  have h2 : ∀ b : ι → ℝ, (keptScore w a b 1 - keptScore w a a 1) -
      (keptScore w a b 0 - keptScore w a a 0) =
      (variance w a - covariance w a b) / (1 - ∑ x, w x * a x) := by
    intro b
    rw [h1 b, h1 a, covariance_self, covariance_comm w b a]
    ring
  refine ⟨h1, h2, fun hlt b ↦ ?_⟩
  have hpos : 0 < 1 - ∑ x, w x * a x := by linarith
  rw [← sub_pos, h2 b, div_pos_iff_of_pos_right hpos, sub_pos]

-- One more failure does not raise the mean success probability of the filtering model.
private theorem keptScore_self_succ_le {w a : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (k : ℕ) : keptScore w a a (k + 1) ≤ keptScore w a a k := by
  have hv : ∀ k x, 0 ≤ w x * (1 - a x) ^ k := fun k x ↦
    mul_nonneg (hw x) (pow_nonneg (by linarith [(ha x).2]) _)
  unfold keptScore
  set D := ∑ x, w x * (1 - a x) ^ k with hD
  set N := ∑ x, w x * (1 - a x) ^ k * a x with hN
  set Q := ∑ x, w x * (1 - a x) ^ k * a x * a x with hQ
  have hD' : ∑ x, w x * (1 - a x) ^ (k + 1) = D - N := by
    rw [hD, hN, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hN' : ∑ x, w x * (1 - a x) ^ (k + 1) * a x = N - Q := by
    rw [hN, hQ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hcheb := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul
    (f := a) (g := a) (w := fun x ↦ w x * (1 - a x) ^ k) (s := Finset.univ)
    (monovaryOn_self a _) (fun x _ ↦ hv k x)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hv k x) (ha x).1
  have hD'0 : 0 ≤ D - N := by
    rw [← hD']
    exact Finset.sum_nonneg fun x _ ↦ hv (k + 1) x
  rw [hD', hN']
  rcases hD'0.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact div_nonneg hN0 (by linarith)
  · rw [div_le_div_iff₀ h (by linarith)]
    nlinarith

/-- **For nonnegative weights and success probabilities $a$ in $[0, 1]$ on finitely many
questions, the mean success probability of a model on the questions weighted by $k$ of its own
failures is at most its mean success probability on all questions, for every $k$; for weights of
sum one and $\mu = \sum_x w(x) a(x) < 1$, the two are equal after one failure exactly when $a$ is
the same on all questions of positive weight.** Let $w(x) \ge 0$ and $0 \le a(x) \le 1$ on a
finite set of questions, and let
$S_k(a) = \sum_x w(x)(1 - a(x))^k a(x) / \sum_x w(x)(1 - a(x))^k$, a quotient by $0$ being read
as $0$. Then:

1. $S_k(a) \le S_0(a)$ for every $k \in \mathbb N$;
2. if $\sum_x w(x) = 1$ and $\mu = \sum_x w(x) a(x) < 1$, then $S_1(a) = S_0(a)$ if and only if
   there is a number $c$ with $a(x) = c$ for every $x$ with $w(x) > 0$.

Source: derived here, using the weighted Chebyshev sum inequality already proved in the library. -/
theorem keptScore_self_le {w a : ι → ℝ} (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    (∀ k, keptScore w a a k ≤ keptScore w a a 0) ∧
    (∑ x, w x = 1 → ∑ x, w x * a x < 1 →
      (keptScore w a a 1 = keptScore w a a 0 ↔ ∃ c, ∀ x, 0 < w x → a x = c)) := by
  have hanti : Antitone (keptScore w a a) :=
    antitone_nat_of_succ_le (keptScore_self_succ_le hw ha)
  refine ⟨fun k ↦ hanti (Nat.zero_le k), fun hs hμ ↦ ?_⟩
  have h1 := (one_failure hs a hμ.ne).1 a
  rw [covariance_self] at h1
  have hpos : 0 < 1 - ∑ x, w x * a x := by linarith
  rw [h1, sub_eq_self, div_eq_zero_iff, or_iff_left hpos.ne']
  -- The variance is a weighted sum of squares.
  have hV : variance w a = ∑ x, w x * (a x - ∑ y, w y * a y) ^ 2 := rfl
  rw [hV]
  constructor
  · intro hV0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _))).1 hV0
    refine ⟨∑ y, w y * a y, fun x hx ↦ ?_⟩
    rcases mul_eq_zero.1 (hterm x (Finset.mem_univ x)) with h' | h'
    · exact absurd h' hx.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h')
  · rintro ⟨c, hc⟩
    have hwa : ∀ x, w x * a x = w x * c := fun x ↦ by
      rcases (hw x).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hc x h]
    have hμc : ∑ x, w x * a x = c := by
      rw [Finset.sum_congr rfl fun x _ ↦ hwa x, ← Finset.sum_mul, hs, one_mul]
    rw [hμc]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases (hw x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hc x h, sub_self]
      ring

/-- **For all $0 < \beta < \mu < 1$ there are two questions with nonnegative weights of sum one
and success probabilities of a first model in $[0, 1]$ with weighted mean $\mu$ such that the
mean success probability of the first model is above that of a model with constant success
probability $\beta$ on all questions and below it on the questions weighted by $k$ failures of the
first model, for every $k \ge 1$.**
Let $0 < \beta < \mu < 1$. There are weights $w(x) \ge 0$ with $\sum_x w(x) = 1$ and success
probabilities $0 \le a(x) \le 1$ on two questions with $\sum_x w(x) a(x) = \mu$ such that, with
$S_k(m) = \sum_x w(x)(1 - a(x))^k m(x) / \sum_x w(x)(1 - a(x))^k$ and $\beta$ the constant
function:

1. $S_0(\beta) < S_0(a)$;
2. $S_k(a) < S_k(\beta)$ for every $k \ge 1$.

Source: derived here. -/
theorem exists_order_reversal {β μ : ℝ} (hβ : 0 < β) (hβμ : β < μ) (hμ : μ < 1) :
    ∃ w a : Fin 2 → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
      ∑ x, w x * a x = μ ∧ keptScore w a (fun _ ↦ β) 0 < keptScore w a a 0 ∧
      ∀ k, 1 ≤ k → keptScore w a a k < keptScore w a (fun _ ↦ β) k := by
  refine ⟨![μ, 1 - μ], ![1, 0], fun x ↦ ?_, by simp, fun x ↦ ?_, by simp, ?_, fun k hk ↦ ?_⟩
  · fin_cases x <;> simp <;> linarith
  · fin_cases x <;> simp
  · simp [keptScore]
    linarith
  · have hk0 : k ≠ 0 := by omega
    have hne : 1 - μ ≠ 0 := by linarith
    simp [keptScore, zero_pow hk0, hne, hβ]

/-- **If $a(x) \ne 1$ whenever $w(x) \ne 0$, multiplying the weights $w(1 - a)^k$ by $1/(1 - a)^k$
and normalizing recovers the original weighted quotient $S_0(m)$, with division by zero read as
zero; if $a(x_0) = 1$ and $k \ge 1$, adding $c$ to $m(x_0)$ leaves every sum over the questions with
the weights $w(1 - a)^k$ and the same fixed multipliers unchanged and adds $c\,w(x_0)$ to
$\sum_x w(x) m(x)$.** Let $w$, $a$ and $m$ be real functions on a finite set of questions,
$k \in \mathbb N$, and $S_0(m) = \sum_x w(x) m(x) / \sum_x w(x)$, a quotient by $0$ being read as
$0$. Then:

1. if $a(x) \ne 1$ for every $x$ with $w(x) \ne 0$, then
   $$\frac{\sum_x w(x)(1 - a(x))^k \, m(x)/(1 - a(x))^k}{\sum_x w(x)(1 - a(x))^k /
   (1 - a(x))^k} = S_0(m);$$
2. if $a(x_0) = 1$, $k \ge 1$ and $m'$ equals $m$ except that $m'(x_0) = m(x_0) + c$, then
   $\sum_x w(x)(1 - a(x))^k g(x) m'(x) = \sum_x w(x)(1 - a(x))^k g(x) m(x)$ for every real
   function $g$, and $\sum_x w(x) m'(x) = \sum_x w(x) m(x) + c\, w(x_0)$.

Source: derived here. -/
theorem keptScore_reweight [DecidableEq ι] (w a m : ι → ℝ) (k : ℕ) :
    ((∀ x, w x ≠ 0 → a x ≠ 1) →
      (∑ x, w x * (1 - a x) ^ k * (m x / (1 - a x) ^ k)) /
        (∑ x, w x * (1 - a x) ^ k * (1 / (1 - a x) ^ k)) = keptScore w a m 0) ∧
    (∀ (x₀ : ι) (c : ℝ), a x₀ = 1 → 1 ≤ k →
      (∀ g : ι → ℝ, ∑ x, w x * (1 - a x) ^ k * (g x * Function.update m x₀ (m x₀ + c) x) =
        ∑ x, w x * (1 - a x) ^ k * (g x * m x)) ∧
      ∑ x, w x * Function.update m x₀ (m x₀ + c) x = ∑ x, w x * m x + c * w x₀) := by
  refine ⟨fun ha ↦ ?_, fun x₀ c hx₀ hk ↦ ⟨fun g ↦ ?_, ?_⟩⟩
  · have hterm : ∀ (f : ι → ℝ) x, w x * (1 - a x) ^ k * (f x / (1 - a x) ^ k) = w x * f x := by
      intro f x
      by_cases hwx : w x = 0
      · simp [hwx]
      · have : (1 - a x) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ha x hwx).symm)
        field_simp
    have hnum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hterm m x
    have hden := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hterm (fun _ ↦ 1) x
    rw [hnum, hden]
    simp [keptScore]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = x₀
    · subst hx
      rw [hx₀, sub_self, zero_pow (by omega)]
      simp
    · rw [Function.update_of_ne hx]
  · have : ∀ x, w x * Function.update m x₀ (m x₀ + c) x =
        w x * m x + if x = x₀ then c * w x₀ else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        simp
        ring
      · simp [hx]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

end MathlibExt.Probability.Statistics.QuestionsThatOneModelFails
