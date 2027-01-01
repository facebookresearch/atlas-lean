/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the current answer with a new one, again and again

A model revises its answer: at each round it writes a new answer, and a judge (a reward model, or
the model itself) keeps one of the current answer and the new one. Each new answer is right with
probability $p$, independently; when exactly one of the two answers is right, the judge keeps the
right one with probability $a$, independently from round to round; otherwise the kept answer is as
right as before. This story motivates the recursion that is studied here: the probability $x_n$ that
the kept answer is right after $n$ rounds satisfies
$x_{n+1} = x_n (1 - (1 - p)(1 - a)) + (1 - x_n) p a$. The random process itself is not formalized.
How good is the answer after many rounds?

* **The limit.** For $0 \le p < 1$ and $0 \le a < 1$, whatever the start, $x_n$ tends geometrically
  to $x_\infty = p a / (p a + (1 - p)(1 - a))$. The factor $a/(1-a)$ occurs once in the odds of the
  limit: $x_\infty/(1-x_\infty) = (p/(1-p)) \cdot (a/(1-a))$.
* **More rounds.** For $0 \le p \le 1$ and $0 \le a \le 1$, the value $x^* = p a / (p a + (1 -
  p)(1 - a))$, read as $0$ when the denominator vanishes, is a fixed point of one round. It is the
  limit from every start when the denominator is positive; otherwise the recursion leaves every
  start unchanged. From the start $x_0 = p$, the probability of a right answer never decreases when
  $a \ge 1/2$ and never increases when $a \le 1/2$; from a start below $x^*$ it never goes beyond
  $x^*$. When $p a + (1 - p)(1 - a) > 0$, a target $t$ is at most $x^*$ exactly when $t (1 - p)(1 -
  a) \le (1 - t) p a$. So, from a start below $x^*$, no number of rounds reaches a target above
  $x^*$.
* **A perfect judge.** With $a = 1$ and $x_0 = p$, $x_n = 1 - (1 - p)^{n+1}$, the pass@$(n + 1)$ of
  $p$: the probability that at least one of $n + 1$ independent answers is right.

## Statements

* `keptRight_tendsto`: the limit and its odds.
* `keptRight_rounds`: the monotonicity from the start $p$, the ceiling, the criterion for a target,
  the perfect judge, and the fixed point.

## Proof

One round is the error-correction update $x_{n+1} = x_n + \lambda (x^* - x_n)$ with
$\lambda = p a + (1 - p)(1 - a)$, whenever $\lambda x^* = p a$, which holds for $\lambda \ne 0$ and
for all probabilities $p$ and $a$. Its closed form $x_n = x^* + (1 - \lambda)^n (x_0 - x^*)$ and its
convergence for $0 < \lambda < 2$ give the limit and the ceiling, with $0 \le 1 - \lambda \le 1$ for
probabilities. From the start $p$, the increments are $(1 - \lambda)^n p (1 - p)(2 a - 1)$.

## References

* A. Madaan and others, *Self-Refine: Iterative Refinement with Self-Feedback*, NeurIPS 2023 (not
  read; unverified): iterative refinement of an answer by a model with its own feedback.
* Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, PNAS 116, 2019,
  Materials and Methods, “Calculation of ξᵢ”, https://doi.org/10.1073/pnas.1908936116 (not read;
  unverified): the stationary mass of a two-state chain.
-/

@[expose] public section

open Filter Topology

namespace Cslib.MachineLearning.VerifiableRewards.RepeatedComparison

/-- **The recursion of repeated comparisons with a new answer.** For real numbers $p$, $a$ and
$x_0$, let $x_{n+1} = x_n \bigl(1 - (1 - p)(1 - a)\bigr) + (1 - x_n)\, p a$. For $p,a,x_0 \in
[0,1]$, $x_n$ models the probability of a right answer after $n$ rounds, when the first answer is
right with probability $x_0$, each new answer is right independently of the past with probability
$p$, and on a mixed pair the judge chooses the right answer with conditional probability $a$ given
the pair and the past.

Source: introduced here. -/
def keptRight (p a x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => keptRight p a x₀ n * (1 - (1 - p) * (1 - a)) + (1 - keptRight p a x₀ n) * (p * a)

/-- **Fixed point of the recursion of repeated comparisons for probabilities $p$ and $a$.** For real
numbers $p$ and $a$, $x^* = p a / \bigl(p a + (1 - p)(1 - a)\bigr)$, read as $0$ when the
denominator is $0$.

Source: For transition probabilities $p a$ and $(1-p)(1-a)$ with positive sum, this is the two-state
stationary mass formula of Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game
transitions*, PNAS 116, 2019, Materials and Methods, “Calculation of ξᵢ”,
https://doi.org/10.1073/pnas.1908936116 (not read; unverified). The zero-denominator convention is
used here. -/
noncomputable def keptRightFixed (p a : ℝ) : ℝ := p * a / (p * a + (1 - p) * (1 - a))

/-! ### One round -/

-- When `λ` times the fixed value is `p a`, one round is the error-correction update toward it.
private theorem keptRight_update {p a : ℝ}
    (h : (p * a + (1 - p) * (1 - a)) * keptRightFixed p a = p * a) (x₀ : ℝ) (n : ℕ) :
    keptRight p a x₀ (n + 1) = keptRight p a x₀ n +
      (p * a + (1 - p) * (1 - a)) * (keptRightFixed p a - keptRight p a x₀ n) := by
  simp only [keptRight]
  linear_combination (-1 : ℝ) * h

-- `λ` times the fixed value is `p a` when `λ ≠ 0`.
private theorem lam_mul_fixed {p a : ℝ} (hlam : p * a + (1 - p) * (1 - a) ≠ 0) :
    (p * a + (1 - p) * (1 - a)) * keptRightFixed p a = p * a := by
  rw [keptRightFixed]
  field_simp

-- `λ` times the fixed value is `p a` for probabilities `p` and `a`.
private theorem lam_mul_fixed_of_mem {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : (p * a + (1 - p) * (1 - a)) * keptRightFixed p a = p * a := by
  by_cases hlam : p * a + (1 - p) * (1 - a) = 0
  · have h1 : 0 ≤ p * a := mul_nonneg hp0 ha0
    have h2 : 0 ≤ (1 - p) * (1 - a) := mul_nonneg (by linarith) (by linarith)
    rw [hlam, zero_mul]
    linarith
  · exact lam_mul_fixed hlam

-- For probabilities `p` and `a`, `0 ≤ 1 - λ ≤ 1`.
private theorem one_sub_lam_mem {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    0 ≤ 1 - (p * a + (1 - p) * (1 - a)) ∧ 1 - (p * a + (1 - p) * (1 - a)) ≤ 1 := by
  have e : 1 - (p * a + (1 - p) * (1 - a)) = p * (1 - a) + a * (1 - p) := by ring
  rw [e]
  constructor
  · exact add_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg ha0 (by linarith))
  · nlinarith [mul_nonneg hp0 ha0, mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 ha1)]

-- For `0 ≤ p < 1` and `0 ≤ a < 1`, `0 < λ ≤ 1`.
private theorem lam_pos_le_one {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < p * a + (1 - p) * (1 - a) ∧ p * a + (1 - p) * (1 - a) ≤ 1 := by
  have h1 : 0 < (1 - p) * (1 - a) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ p * a := mul_nonneg hp0 ha0
  refine ⟨by linarith, ?_⟩
  have := (one_sub_lam_mem hp0 hp1.le ha0 ha1.le).1
  linarith

/-! ### The theorems -/

/-- **For $0 \le p < 1$ and $0 \le a < 1$, the recursion of repeated comparisons tends from every
start to the value whose odds are those of a new answer times $a / (1 - a)$.** A model revises an
answer in rounds: at each round it writes a new answer, right with probability $p$, and a judge
keeps one of the current answer and the new one; when exactly one of the two is right, the judge
keeps the right one with probability $a$, and otherwise the kept answer is as right as before. This
motivates the recursion studied here: let $x_0$ be a real number and $x_{n+1} = x_n (1 - (1 - p)(1 -
a)) + (1 - x_n) p a$. This models the probability that the kept answer is right after $n$ rounds,
when the first answer is right with probability $x_0 \in [0,1]$, new answers are right independently
of the past with probability $p$, and the judge is right with conditional probability $a$ given any
mixed pair and past. Let $\lambda = p a + (1 - p)(1 - a)$ and $x_\infty = p a / \lambda$. If $0 \le
p < 1$ and $0 \le a < 1$, then for every start $x_0$:

1. $x_n = x_\infty + (1 - \lambda)^n (x_0 - x_\infty)$ for every $n$;
2. $x_n$ tends to $x_\infty$;
3. $x_\infty / (1 - x_\infty) = (p / (1 - p)) \cdot (a / (1 - a))$.

The factor $a / (1 - a)$ occurs once in the odds of the limit, not once per round.

Source: derived here, except for the value $p a / \lambda$ of the limit, which is the stationary
mass of a two-state chain with the probabilities $p a$ and $(1 - p)(1 - a)$ of changing state: Su,
McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, PNAS 116, 2019, Materials and
Methods, “Calculation of ξᵢ”, https://doi.org/10.1073/pnas.1908936116 (not read; unverified). The
iterative refinement of an answer by a model with its own feedback is the subject of A. Madaan and
others, *Self-Refine: Iterative Refinement with Self-Feedback*, NeurIPS 2023 (not read;
unverified). -/
theorem keptRight_tendsto (p a x₀ : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∀ n, keptRight p a x₀ n = keptRightFixed p a +
      (1 - (p * a + (1 - p) * (1 - a))) ^ n * (x₀ - keptRightFixed p a)) ∧
    Tendsto (keptRight p a x₀) atTop (𝓝 (keptRightFixed p a)) ∧
    keptRightFixed p a / (1 - keptRightFixed p a) = p / (1 - p) * (a / (1 - a)) := by
  obtain ⟨hl0, hl1⟩ := lam_pos_le_one hp0 hp1 ha0 ha1
  have hv := keptRight_update (lam_mul_fixed hl0.ne') x₀
  refine ⟨fun n ↦ MathlibExt.AffineRecurrence.errorCorrection_eq _ _ hv n,
    MathlibExt.AffineRecurrence.errorCorrection_tendsto _ _ hv hl0 (by linarith), ?_⟩
  have hp : 1 - p ≠ 0 := by linarith
  have ha : 1 - a ≠ 0 := by linarith
  have hone : 1 - keptRightFixed p a = (1 - p) * (1 - a) / (p * a + (1 - p) * (1 - a)) := by
    rw [keptRightFixed]
    field_simp
    ring
  rw [hone, keptRightFixed, div_div_div_cancel_right₀ hl0.ne']
  field_simp

/-- **For $0 \le p, a \le 1$, the recursion of repeated comparisons from the start $x_0 = p$ does
not decrease when $a \ge 1/2$ and does not increase when $a \le 1/2$, and from a start at most the
fixed point it stays at most the fixed point.** A model revises an answer in rounds: at each round
it writes a new answer, right with probability $p$, and a judge keeps one of the current answer and
the new one; when exactly one of the two is right, the judge keeps the right one with probability
$a$, and otherwise the kept answer is as right as before. This motivates the recursion studied here:
let $x_0$ be a real number and $x_{n+1} = x_n (1 - (1 - p)(1 - a)) + (1 - x_n) p a$. Let $0 \le p
\le 1$ and $0 \le a \le 1$, $\lambda = p a + (1 - p)(1 - a)$ and $x^* = p a / \lambda$, with $x^* =
0$ when $\lambda = 0$. Then:

1. if $a \ge 1/2$, from the start $x_0 = p$ the sequence $x_n$ is nondecreasing and at most $x^*$;
2. if $a \le 1/2$, from the start $x_0 = p$ the sequence $x_n$ is nonincreasing;
3. from every start $x_0 \le x^*$, $x_n \le x^*$ for every $n$;
4. if $\lambda > 0$, a target $t$ satisfies $t \le x^*$ exactly when
   $t (1 - p)(1 - a) \le (1 - t) p a$;
5. with a perfect judge, $a = 1$, from the start $x_0 = p$, $x_n = 1 - (1 - p)^{n+1}$, the
   pass@$(n + 1)$ of $p$: the probability that at least one of $n + 1$ independent answers is
   right;
6. from the start $x_0 = x^*$, $x_n = x^*$ for every $n$; if $\lambda > 0$, $x_n$ tends to $x^*$
   from every start $x_0$; if $\lambda = 0$, $x_n = x_0$ for every $n$ and every start $x_0$.

Source: For $\lambda > 0$, the value in item 6 specializes the two-state stationary mass formula of
Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, PNAS 116, 2019, Materials
and Methods, “Calculation of ξᵢ”, https://doi.org/10.1073/pnas.1908936116 (not read; unverified).
Derived here: items 1 to 5 and the iteration statements in item 6. Iterative refinement with
self-feedback is the subject of A. Madaan and others, *Self-Refine: Iterative Refinement with
Self-Feedback*, NeurIPS 2023 (not read; unverified). -/
theorem keptRight_rounds (p a : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 / 2 ≤ a → Monotone (keptRight p a p) ∧ ∀ n, keptRight p a p n ≤ keptRightFixed p a) ∧
    (a ≤ 1 / 2 → Antitone (keptRight p a p)) ∧
    (∀ x₀, x₀ ≤ keptRightFixed p a → ∀ n, keptRight p a x₀ n ≤ keptRightFixed p a) ∧
    (0 < p * a + (1 - p) * (1 - a) → ∀ t,
      t ≤ keptRightFixed p a ↔ t * ((1 - p) * (1 - a)) ≤ (1 - t) * (p * a)) ∧
    (a = 1 → ∀ n, keptRight p a p n = passAtK (n + 1) p) ∧
    (∀ n, keptRight p a (keptRightFixed p a) n = keptRightFixed p a) ∧
    (0 < p * a + (1 - p) * (1 - a) → ∀ x₀,
      Tendsto (keptRight p a x₀) atTop (𝓝 (keptRightFixed p a))) ∧
    (p * a + (1 - p) * (1 - a) = 0 → ∀ x₀ n, keptRight p a x₀ n = x₀) := by
  have h := lam_mul_fixed_of_mem hp0 hp1 ha0 ha1
  obtain ⟨hc0, hc1⟩ := one_sub_lam_mem hp0 hp1 ha0 ha1
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hclosed : ∀ x₀ n, keptRight p a x₀ n = keptRightFixed p a +
      (1 - (p * a + (1 - p) * (1 - a))) ^ n * (x₀ - keptRightFixed p a) := fun x₀ n ↦
    MathlibExt.AffineRecurrence.errorCorrection_eq _ _ (keptRight_update h x₀) n
  -- from the start `p`, the increments are `(1 - λ)^n p (1 - p) (2 a - 1)`
  have hinc : ∀ n, keptRight p a p (n + 1) - keptRight p a p n =
      (1 - (p * a + (1 - p) * (1 - a))) ^ n * (p * (1 - p) * (2 * a - 1)) := fun n ↦ by
    rw [hclosed p (n + 1), hclosed p n]
    linear_combination (1 - (p * a + (1 - p) * (1 - a))) ^ n * h
  -- below the fixed value, the sequence stays below it
  have hceil : ∀ x₀, x₀ ≤ keptRightFixed p a → ∀ n, keptRight p a x₀ n ≤ keptRightFixed p a := by
    intro x₀ hx₀ n
    rw [hclosed x₀ n]
    nlinarith [pow_nonneg hc0 n]
  refine ⟨fun ha2 ↦ ⟨monotone_nat_of_le_succ fun n ↦ ?_, hceil p ?_⟩, fun ha2 ↦
    antitone_nat_of_succ_le fun n ↦ ?_, hceil, fun hl t ↦ ?_, fun ha2 n ↦ ?_, fun n ↦ ?_,
    fun hl x₀ ↦ ?_, fun hl x₀ n ↦ ?_⟩
  · have := hinc n
    have : 0 ≤ (1 - (p * a + (1 - p) * (1 - a))) ^ n * (p * (1 - p) * (2 * a - 1)) :=
      mul_nonneg (pow_nonneg hc0 n) (mul_nonneg hpp (by linarith))
    linarith
  · by_cases hl : p * a + (1 - p) * (1 - a) = 0
    · have hpa : p * a = 0 := by
        have h1 : 0 ≤ p * a := mul_nonneg hp0 ha0
        have h2 : 0 ≤ (1 - p) * (1 - a) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hp' : p = 0 := by
        rcases mul_eq_zero.1 hpa with h' | h'
        · exact h'
        · linarith
      rw [keptRightFixed, hl, div_zero, hp']
    · have hl' : 0 < p * a + (1 - p) * (1 - a) :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg hp0 ha0)
          (mul_nonneg (by linarith) (by linarith))) (Ne.symm hl)
      rw [keptRightFixed, le_div_iff₀ hl']
      nlinarith [mul_nonneg hpp (by linarith : (0 : ℝ) ≤ 2 * a - 1)]
  · have := hinc n
    have : (1 - (p * a + (1 - p) * (1 - a))) ^ n * (p * (1 - p) * (2 * a - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hc0 n)
        (mul_nonpos_of_nonneg_of_nonpos hpp (by linarith))
    linarith
  · rw [keptRightFixed, le_div_iff₀ hl]
    constructor <;> intro h' <;> linarith
  · subst ha2
    rw [passAtK]
    induction n with
    | zero => simp [keptRight]
    | succ n ih =>
      simp only [keptRight] at ih ⊢
      rw [ih]
      ring
  · rw [hclosed, sub_self, mul_zero, add_zero]
  · exact MathlibExt.AffineRecurrence.errorCorrection_tendsto _ _ (keptRight_update h x₀) hl
      (by linarith)
  · rw [hclosed, hl, sub_zero, one_pow, one_mul, add_sub_cancel]

end Cslib.MachineLearning.VerifiableRewards.RepeatedComparison
