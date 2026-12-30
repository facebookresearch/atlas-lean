/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rewarding the rank instead of the score

The scores of a judge have no fixed scale. Draw $K \ge 2$ answers $y_1, \dots, y_K$ independently
from the same policy and reward answer $i$ by the fraction $R_i$ of the others it beats, a tie
counting one half. What does a policy learn from this reward? Here the answers form a finite set $Y$
with a real score $r$, the policy is a law $\pi$ on $Y$, and the win rate $W_\pi(a)$ of an answer is
the probability that an answer drawn from $\pi$ has a lower score, plus half the probability of a
tie.

* `winRate`, `rankReward`: the win rate and the rank reward.
* `mean_rank_update`: for $K \ge 2$, the mean of $\frac{1}{K} \sum_i R_i (e_{y_i} - \pi)$, the
  policy-gradient estimate for softmax logits, is $\pi(k)(W_\pi(k) - 1/2)$ at every answer $k$; the
  mean reward is always $1/2$ and says nothing about progress, and only the order of the scores
  matters.
* `rank_flow`: along a positive probability solution of $\pi_t' = \pi_t(W_{\pi_t} - 1/2)$, the odds
  of a score at least $c$ are multiplied by $e^{t/2}$ when some score is at least $c$ and some below
  it. The mean score has derivative $\frac{1}{4} E|r(Y) - r(Y')|$ for independent draws $Y,Y'$ from
  $\pi_t$, and the total probability of the answers of best score tends to $1$. A solution is given;
  its existence is not claimed.
* `plain_gradient_example`: in an example with three answers, a small step of the logits along the
  mean update itself makes the best answer rarer and lowers the mean score.

**Reading.** The flow is that of the logits along $W_\pi - 1/2$. Strictly increasing transformations
of the score preserve the win rates and rank rewards. What they lose is the size of the differences:
the scores $0$, $1/200$ and $1$ of the example are treated like $0$, $1$ and $2$. Nothing is claimed
on which dynamics one finds in practice, on noisy scores, on the existence of the flow, or on finite
steps beyond the example.

## Implementation notes

Answers form a finite type `Y`; the score is `r : Y → ℝ` and the laws are real functions
`π : Y → ℝ`, with the conditions on the statements that use them. A group of `K` answers is a
function `Fin K → Y` with the weight `∏ m, π (y m)`, and means are the finite `expectation` of the
finite probability library. The flow is a family `π : ℝ → Y → ℝ` with the derivatives given as
hypotheses; the softmax and its derivative along a line of logits come from the softmax library.

## References

* D. Wierstra et al., *Natural Evolution Strategies*, Journal of Machine Learning Research 15, 2014
  (not read; unverified): rank-based fitness shaping with natural-gradient steps.
-/

@[expose] public section

namespace Cslib.MachineLearning.RankRewards

open Finset Filter Topology MathlibExt.Probability.FiniteProbability

variable {Y : Type*} [Fintype Y]

/-- **Credit of one answer against another.** Let $Y$ be a set of answers with a real score $r$. The
credit of the answer $a$ against the answer $b$ is $c(a, b) = 1$ if $r(b) < r(a)$, $1/2$ if $r(a) =
r(b)$ and $0$ otherwise.

Source: introduced here as notation. -/
noncomputable def credit (r : Y → ℝ) (a b : Y) : ℝ :=
  if r b < r a then 1 else if r a = r b then 1 / 2 else 0

/-- **Win rate.** Let $Y$ be a finite set of answers, $r$ a real score on $Y$ and $\pi$ real weights
on $Y$. The win rate of an answer $a$ is $W_\pi(a) = \sum_b \pi(b) c(a, b)$, where the credit
$c(a, b)$ of $a$ against $b$ is $1$ if $r(b) < r(a)$, $1/2$ if $r(a) = r(b)$ and $0$ otherwise: a
tie counts one half. When $\pi$ is a probability law, $W_\pi(a)$ is the probability that an answer
drawn from $\pi$ has a lower score than $a$, plus half the probability that it has the same score.

Source: introduced here. -/
noncomputable def winRate (r : Y → ℝ) (π : Y → ℝ) (a : Y) : ℝ :=
  ∑ b, π b * credit r a b

/-- **Rank reward.** Let $Y$ be a finite set of answers with a real score $r$, and $y_1, \dots, y_K$
a group of $K$ answers. For $K \ge 2$, the rank reward of answer $i$ is $R_i = \frac{1}{K - 1}
\sum_{j \ne i} c(y_i,y_j)$, where $c(a,b)$ is $1$ for a win, $1/2$ for a tie and $0$ for a loss,
higher scores winning. For $K=1$ the empty sum divided by zero gives $0$; for $K=0$ there is no
index $i$.

Source: introduced here. -/
noncomputable def rankReward (r : Y → ℝ) {K : ℕ} (y : Fin K → Y) (i : Fin K) : ℝ :=
  (∑ j ∈ univ.erase i, credit r (y i) (y j)) / ((K : ℝ) - 1)

/-! ### Credits -/

omit [Fintype Y] in
-- The credits of two answers against each other add up to `1`.
private theorem credit_add (r : Y → ℝ) (a b : Y) : credit r a b + credit r b a = 1 := by
  unfold credit
  rcases lt_trichotomy (r a) (r b) with h | h | h
  · simp [h, not_lt.2 h.le, h.ne]
  · simp [h]
    norm_num
  · simp [h, not_lt.2 h.le, h.ne]

omit [Fintype Y] in
-- Answers of equal score get the same credits.
private theorem credit_congr {r : Y → ℝ} {a a' : Y} (h : r a = r a') (b : Y) :
    credit r a b = credit r a' b := by
  simp only [credit, h]

omit [Fintype Y] in
-- The credits depend only on the order of the scores.
private theorem credit_comp {f : ℝ → ℝ} (hf : StrictMono f) (r : Y → ℝ) (a b : Y) :
    credit (f ∘ r) a b = credit r a b := by
  simp only [credit, Function.comp, hf.lt_iff_lt, hf.injective.eq_iff]

omit [Fintype Y] in
-- The score difference times the centred credit is half the distance of the scores.
private theorem mul_credit_eq_abs (r : Y → ℝ) (a b : Y) :
    (r a - r b) * (credit r a b - 1 / 2) = |r a - r b| / 2 := by
  unfold credit
  rcases lt_trichotomy (r a) (r b) with h | h | h
  · simp only [not_lt.2 h.le, h.ne, ↓reduceIte]
    rw [abs_of_neg (by linarith)]
    ring
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [abs_of_pos (by linarith)]
    ring

omit [Fintype Y] in
-- Within a set of answers, the mean credit of one answer against another is half the square
-- of their mass.
private theorem sum_sum_credit (r : Y → ℝ) (π : Y → ℝ) (s : Finset Y) :
    ∑ k ∈ s, ∑ j ∈ s, π k * π j * credit r k j = (∑ k ∈ s, π k) ^ 2 / 2 := by
  have h1 : ∑ k ∈ s, ∑ j ∈ s, π k * π j * credit r k j =
      ∑ k ∈ s, ∑ j ∈ s, π k * π j * credit r j k := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ k ∈ s, ∑ j ∈ s, π k * π j * credit r k j +
      ∑ k ∈ s, ∑ j ∈ s, π k * π j * credit r j k = (∑ k ∈ s, π k) ^ 2 := by
    rw [← sum_add_distrib, sq, sum_mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [← mul_add, credit_add, mul_one]
  linarith

/-! ### The mean update -/

-- A sum over the answers weighted by a law, as a sum over all answers of the law against the
-- answer, gives the win rate.
private theorem expectation_credit (r : Y → ℝ) (π : Y → ℝ) (k : Y) :
    expectation π (credit r k) = winRate r π k := rfl

-- The mean of the rank reward of the `i`-th answer on the event that it is `k`.
private theorem expectation_rankReward_ind [DecidableEq Y] (r : Y → ℝ) {π : Y → ℝ}
    (hπ : ∑ y, π y = 1) {K : ℕ} (hK : 2 ≤ K) (i : Fin K) (k : Y) :
    expectation (fun y : Fin K → Y => ∏ m, π (y m))
      (fun y => rankReward r y i * (if y i = k then 1 else 0)) = π k * winRate r π k := by
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpt : ∀ y : Fin K → Y, rankReward r y i * (if y i = k then 1 else 0) =
      ((K : ℝ) - 1)⁻¹ * ∑ j ∈ univ.erase i, (if y i = k then 1 else 0) * credit r k (y j) :=
    fun y => by
      rw [rankReward, div_eq_inv_mul, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases h : y i = k
      · simp [h]
      · simp [h]
  simp only [hpt]
  rw [expectation_const_mul, expectation_sum]
  have hterm : ∀ j ∈ univ.erase i, expectation (fun y : Fin K → Y => ∏ m, π (y m))
      (fun y => (if y i = k then 1 else 0) * credit r k (y j)) = π k * winRate r π k := by
    intro j hj
    rw [expectation_pi_eval_mul_eval hπ (Ne.symm (ne_of_mem_erase hj))
      (fun a => if a = k then (1 : ℝ) else 0) (credit r k), expectation_credit]
    congr 1
    simp [expectation]
  rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

/-- **For $K \ge 2$ independent samples and weights that sum to $1$, the mean of
$\frac{1}{K} \sum_i R_i ([y_i = k] - \pi(k))$ is $\pi(k)(W_\pi(k) - 1/2)$ at every answer $k$, the
mean rank reward is $1/2$, and only the order of the scores matters.** Let $Y$ be a finite set of
answers with a real score $r$, and $\pi$ real weights on $Y$ with $\sum_y \pi(y) = 1$. A group
$y_1, \dots, y_K$ of $K$ answers has the weight $\pi(y_1) \cdots \pi(y_K)$, that of $K$ independent
draws from $\pi$ when $\pi$ is a probability law; means are taken with these weights. Write
$W_\pi(a)$ for the win rate of $a$, $R_i$ for the rank reward of the $i$-th answer of a group, ties
counting one half, and $[y_i = k]$ for $1$ if $y_i = k$ and $0$ otherwise. Then:

1. for $K \ge 2$ and every answer $k$, the mean of $\frac{1}{K} \sum_i R_i ([y_i = k] - \pi(k))$ is
   $\pi(k)(W_\pi(k) - 1/2)$;
2. for $K \ge 2$ and every $i$, the mean of $R_i$ is $1/2$;
3. $\sum_k \pi(k) W_\pi(k) = 1/2$;
4. for every strictly increasing $f : \mathbb{R} \to \mathbb{R}$, the win rates and the rank rewards
   for the score $f \circ r$ are those for $r$.

Source: the rank-based fitness shaping and invariance under strictly increasing transformations
behind item 4 are described by D. Wierstra et al., *Natural Evolution Strategies*, Journal of
Machine Learning Research 15, 2014 (not read; unverified). Derived here: items 1 to 3 for the stated
half-tie credit and real product weights. -/
theorem mean_rank_update [DecidableEq Y] (r : Y → ℝ) {π : Y → ℝ} (hπ : ∑ y, π y = 1) :
    (∀ {K : ℕ}, 2 ≤ K → ∀ k, expectation (fun y : Fin K → Y => ∏ m, π (y m))
      (fun y => (∑ i, rankReward r y i * ((if y i = k then 1 else 0) - π k)) / K) =
        π k * (winRate r π k - 1 / 2)) ∧
    (∀ {K : ℕ}, 2 ≤ K → ∀ i : Fin K,
      expectation (fun y : Fin K → Y => ∏ m, π (y m)) (fun y => rankReward r y i) = 1 / 2) ∧
    ∑ k, π k * winRate r π k = 1 / 2 ∧
    ∀ {f : ℝ → ℝ}, StrictMono f → winRate (f ∘ r) π = winRate r π ∧
      ∀ {K : ℕ} (y : Fin K → Y) (i : Fin K), rankReward (f ∘ r) y i = rankReward r y i := by
  -- the mean reward
  have hhalf : ∑ k, π k * winRate r π k = 1 / 2 := by
    have h := sum_sum_credit r π univ
    rw [hπ] at h
    simp only [winRate, mul_sum, ← mul_assoc] at h ⊢
    linarith
  -- the mean of a rank reward
  have hmean : ∀ {K : ℕ}, 2 ≤ K → ∀ i : Fin K,
      expectation (fun y : Fin K → Y => ∏ m, π (y m)) (fun y => rankReward r y i) = 1 / 2 := by
    intro K hK i
    have hsplit : ∀ y : Fin K → Y, rankReward r y i =
        ∑ k, rankReward r y i * (if y i = k then 1 else 0) := fun y => by
      rw [← mul_sum, sum_ite_eq]
      simp
    rw [show (fun y : Fin K → Y => rankReward r y i) =
      fun y => ∑ k, rankReward r y i * (if y i = k then 1 else 0) from funext hsplit,
      expectation_sum]
    simp only [expectation_rankReward_ind r hπ hK]
    exact hhalf
  refine ⟨fun {K} hK k => ?_, hmean, hhalf, fun {f} hf => ⟨?_, fun {K} y i => ?_⟩⟩
  · -- the mean update
    have hpt : ∀ y : Fin K → Y, (∑ i, rankReward r y i * ((if y i = k then 1 else 0) - π k)) /
        K = (K : ℝ)⁻¹ * ∑ i, (rankReward r y i * (if y i = k then 1 else 0) -
          π k * rankReward r y i) := fun y => by
      rw [div_eq_inv_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    simp only [hpt]
    rw [expectation_const_mul, expectation_sum]
    have hterm : ∀ i : Fin K, expectation (fun y : Fin K → Y => ∏ m, π (y m))
        (fun y => rankReward r y i * (if y i = k then 1 else 0) - π k * rankReward r y i) =
        π k * (winRate r π k - 1 / 2) := fun i => by
      rw [expectation_sub, expectation_rankReward_ind r hπ hK, expectation_const_mul,
        hmean hK]
      ring
    rw [sum_congr rfl fun i _ => hterm i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    field_simp
  · funext a
    simp only [winRate, credit_comp hf]
  · simp only [rankReward, credit_comp hf]

/-! ### The flow -/

-- The mean centred win rate over the answers of score at least `c` is `S (1 - S) / 2`, with `S`
-- their mass.
private theorem sum_filter_winRate (r : Y → ℝ) {π : Y → ℝ} (hπ : ∑ y, π y = 1) (c : ℝ) :
    ∑ k ∈ univ.filter (fun k => c ≤ r k), π k * (winRate r π k - 1 / 2) =
      (∑ k ∈ univ.filter (fun k => c ≤ r k), π k) *
        (1 - ∑ k ∈ univ.filter (fun k => c ≤ r k), π k) / 2 := by
  set A := univ.filter (fun k => c ≤ r k) with hA
  set S := ∑ k ∈ A, π k with hS
  have hcompl : ∑ j ∈ univ.filter (fun k => ¬ c ≤ r k), π j = 1 - S := by
    rw [← hπ, ← sum_filter_add_sum_filter_not univ (fun k => c ≤ r k)]
    ring
  have hW : ∀ k ∈ A, π k * winRate r π k =
      ∑ j ∈ A, π k * π j * credit r k j + π k * (1 - S) := fun k hk => by
    have hk' : c ≤ r k := (mem_filter.1 hk).2
    rw [winRate, mul_sum, ← sum_filter_add_sum_filter_not univ (fun j => c ≤ r j), ← hcompl,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · refine sum_congr rfl fun j hj => ?_
      have hj' : r j < c := not_le.1 (mem_filter.1 hj).2
      have : credit r k j = 1 := by simp [credit, show r j < r k by linarith]
      rw [this]
      ring
  have h1 : ∑ k ∈ A, π k * (winRate r π k - 1 / 2) =
      ∑ k ∈ A, ∑ j ∈ A, π k * π j * credit r k j + S * (1 - S) - S / 2 := by
    rw [show ∑ k ∈ A, π k * (winRate r π k - 1 / 2) =
      ∑ k ∈ A, π k * winRate r π k - (∑ k ∈ A, π k) / 2 by
        rw [sum_div, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring, sum_congr rfl hW, sum_add_distrib, ← sum_mul]
  rw [h1, sum_sum_credit]
  ring

-- The rate of change of the mean score is a quarter of the mean distance of two scores.
private theorem sum_winRate_mul_score (r : Y → ℝ) {π : Y → ℝ} (hπ : ∑ y, π y = 1) :
    ∑ k, π k * (winRate r π k - 1 / 2) * r k =
      (∑ j, ∑ k, π j * π k * |r j - r k|) / 4 := by
  set D := ∑ k, π k * (winRate r π k - 1 / 2) * r k with hD
  have h1 : D = ∑ k, ∑ j, π k * π j * (r k * (credit r k j - 1 / 2)) := by
    rw [hD]
    refine sum_congr rfl fun k _ => ?_
    have : winRate r π k - 1 / 2 = ∑ j, π j * (credit r k j - 1 / 2) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ, winRate]
      ring
    rw [this, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h2 : D = ∑ k, ∑ j, π k * π j * (- r j * (credit r k j - 1 / 2)) := by
    rw [h1, Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    have := credit_add r j k
    have h : credit r j k - 1 / 2 = -(credit r k j - 1 / 2) := by linarith
    rw [h]
    ring
  have h3 : 2 * D = ∑ k, ∑ j, π k * π j * |r k - r j| / 2 := by
    rw [two_mul]
    nth_rewrite 1 [h1]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := mul_credit_eq_abs r k j
    rw [← mul_add, show r k * (credit r k j - 1 / 2) + -r j * (credit r k j - 1 / 2) =
      (r k - r j) * (credit r k j - 1 / 2) by ring, this]
    ring
  have h4 : ∑ k, ∑ j, π k * π j * |r k - r j| / 2 =
      (∑ k, ∑ j, π k * π j * |r k - r j|) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [sum_div]
  rw [h4] at h3
  linarith

-- A function with zero derivative everywhere is constant.
private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- **Along any solution of the flow $\pi_t'(k) = \pi_t(k)(W_{\pi_t}(k) - 1/2)$ with positive laws,
the odds of the answers of score at least $c$ grow exactly like $e^{t/2}$ when some score is at
least $c$ and some is below $c$, answers of equal score keep their ratio, the mean score has
derivative $\frac{1}{4} E|r(Y) - r(Y')| \ge 0$, and the probability of the answers of best score
tends to $1$.** Let $Y$ be a finite set of answers with a real score $r$, and $t \mapsto \pi_t$ a
family of probability laws on $Y$, indexed by the real numbers, with $\pi_t(k) > 0$ and
$\pi_t'(k) = \pi_t(k)(W_{\pi_t}(k) - 1/2)$ for every $t$ and $k$, where $W_\pi(k)$ is the win rate
of $k$, ties counting one half. Then:

1. for every $c$ such that some answer has score at least $c$ and some has score below $c$, the mass
   $S_t$ of the answers of score at least $c$ satisfies $S_t/(1 - S_t) = e^{t/2} S_0/(1 - S_0)$ for
   every $t$;
2. for any two answers $a$, $b$ of equal score, $\pi_t(a)/\pi_t(b) = \pi_0(a)/\pi_0(b)$ for every
   $t$;
3. the mean score $\sum_k \pi_t(k) r(k)$ has derivative
   $\frac{1}{4} \sum_{j, k} \pi_t(j) \pi_t(k) |r(j) - r(k)|$ at every $t$;
4. the mean score is a nondecreasing function of $t$;
5. the probability of the answers of greatest score tends to $1$ as $t \to \infty$.

Source: derived here. Replacing the fitness of a group of samples by a function of their ranks,
together with natural-gradient steps, is used in D. Wierstra et al., *Natural Evolution Strategies*,
Journal of Machine Learning Research 15, 2014 (not read; unverified). -/
theorem rank_flow (r : Y → ℝ) {π : ℝ → Y → ℝ} (hpos : ∀ t k, 0 < π t k)
    (hsum : ∀ t, ∑ k, π t k = 1)
    (hπ : ∀ t k, HasDerivAt (fun s => π s k) (π t k * (winRate r (π t) k - 1 / 2)) t) :
    (∀ c : ℝ, (∃ k, c ≤ r k) → (∃ k, r k < c) → ∀ t,
      (∑ k ∈ univ.filter (fun k => c ≤ r k), π t k) /
          (1 - ∑ k ∈ univ.filter (fun k => c ≤ r k), π t k) =
        Real.exp (t / 2) * ((∑ k ∈ univ.filter (fun k => c ≤ r k), π 0 k) /
          (1 - ∑ k ∈ univ.filter (fun k => c ≤ r k), π 0 k))) ∧
    (∀ a b, r a = r b → ∀ t, π t a / π t b = π 0 a / π 0 b) ∧
    (∀ t, HasDerivAt (fun s => ∑ k, π s k * r k)
      ((∑ j, ∑ k, π t j * π t k * |r j - r k|) / 4) t) ∧
    Monotone (fun t => ∑ k, π t k * r k) ∧
    Tendsto (fun t => ∑ k ∈ univ.filter (fun k => ∀ j, r j ≤ r k), π t k) atTop (𝓝 1) := by
  -- the odds of the answers of score at least `c`
  have hodds : ∀ c : ℝ, (∃ k, c ≤ r k) → (∃ k, r k < c) → ∀ t,
      (∑ k ∈ univ.filter (fun k => c ≤ r k), π t k) /
          (1 - ∑ k ∈ univ.filter (fun k => c ≤ r k), π t k) =
        Real.exp (t / 2) * ((∑ k ∈ univ.filter (fun k => c ≤ r k), π 0 k) /
          (1 - ∑ k ∈ univ.filter (fun k => c ≤ r k), π 0 k)) := by
    intro c ⟨a, ha⟩ ⟨b, hb⟩
    set S : ℝ → ℝ := fun t => ∑ k ∈ univ.filter (fun k => c ≤ r k), π t k with hSdef
    have hS0 : ∀ t, 0 < S t := fun t =>
      sum_pos (fun k _ => hpos t k) ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩
    have hS1 : ∀ t, S t < 1 := fun t => by
      have h := sum_filter_add_sum_filter_not univ (fun k => c ≤ r k) (π t)
      rw [hsum t] at h
      have : 0 < ∑ k ∈ univ.filter (fun k => ¬ c ≤ r k), π t k :=
        sum_pos (fun k _ => hpos t k) ⟨b, mem_filter.2 ⟨mem_univ _, not_le.2 hb⟩⟩
      simp only [hSdef]
      linarith
    have hS : ∀ t, HasDerivAt S (S t * (1 - S t) / 2) t := fun t => by
      have h := HasDerivAt.fun_sum (u := univ.filter (fun k => c ≤ r k))
        (A := fun k s => π s k) fun k _ => hπ t k
      rw [sum_filter_winRate r (hsum t) c] at h
      exact h
    set O : ℝ → ℝ := fun t => S t / (1 - S t) with hOdef
    have hO : ∀ t, HasDerivAt O (O t / 2) t := fun t => by
      have hne : 1 - S t ≠ 0 := by linarith [hS1 t]
      have h := (hS t).div ((hS t).const_sub 1) hne
      convert h using 1
      simp only [hOdef]
      field_simp
      ring
    have hf : ∀ t, HasDerivAt (fun s => O s * Real.exp (-(s / 2))) 0 t := fun t => by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2))) (Real.exp (-(t / 2)) * -(1 / 2)) t :=
        ((hasDerivAt_id t).div_const 2).neg.exp
      convert (hO t).mul he using 1
      ring
    intro t
    have h := eq_of_hasDerivAt_zero hf t
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one] at h
    change O t = Real.exp (t / 2) * O 0
    rw [← h, mul_comm, mul_assoc, ← Real.exp_add]
    simp
  refine ⟨hodds, fun a b hab t => ?_, fun t => ?_, ?_, ?_⟩
  · -- answers of equal score keep their ratio
    have hW : ∀ t, winRate r (π t) a = winRate r (π t) b := fun t => by
      simp only [winRate, credit_congr hab]
    have hg : ∀ t, HasDerivAt (fun s => π s a / π s b) 0 t := fun t => by
      have h := (hπ t a).div (hπ t b) (hpos t b).ne'
      convert h using 1
      rw [hW t]
      ring
    exact eq_of_hasDerivAt_zero hg t
  · -- the mean score
    have h := HasDerivAt.fun_sum (u := univ) (A := fun k s => π s k * r k)
      fun k _ => (hπ t k).mul_const (r k)
    rw [sum_winRate_mul_score r (hsum t)] at h
    exact h
  · -- the mean score does not decrease
    have hd : ∀ t, HasDerivAt (fun s => ∑ k, π s k * r k)
        ((∑ j, ∑ k, π t j * π t k * |r j - r k|) / 4) t := fun t => by
      have h := HasDerivAt.fun_sum (u := univ) (A := fun k s => π s k * r k)
        fun k _ => (hπ t k).mul_const (r k)
      rw [sum_winRate_mul_score r (hsum t)] at h
      exact h
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    exact div_nonneg (sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hpos t j).le (hpos t k).le) (abs_nonneg _)) (by norm_num)
  · -- the answers of best score
    have hne : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hsum 0
      simp at this
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max r
    have hset : univ.filter (fun k => ∀ j, r j ≤ r k) = univ.filter (fun k => r x₀ ≤ r k) := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h x₀, fun h j => (hx₀ j).trans h⟩
    rw [hset]
    by_cases hall : ∃ k, r k < r x₀
    · have h := hodds (r x₀) ⟨x₀, le_rfl⟩ hall
      set S : ℝ → ℝ := fun t => ∑ k ∈ univ.filter (fun k => r x₀ ≤ r k), π t k with hSdef
      obtain ⟨b, hb⟩ := hall
      have hS1 : ∀ t, S t < 1 := fun t => by
        have h := sum_filter_add_sum_filter_not univ (fun k => r x₀ ≤ r k) (π t)
        rw [hsum t] at h
        have : 0 < ∑ k ∈ univ.filter (fun k => ¬ r x₀ ≤ r k), π t k :=
          sum_pos (fun k _ => hpos t k) ⟨b, mem_filter.2 ⟨mem_univ _, not_le.2 hb⟩⟩
        simp only [hSdef]
        linarith
      have hS0 : 0 < S 0 :=
        sum_pos (fun k _ => hpos 0 k) ⟨x₀, mem_filter.2 ⟨mem_univ _, le_rfl⟩⟩
      set O₀ := S 0 / (1 - S 0) with hO₀
      have hO₀pos : 0 < O₀ := div_pos hS0 (by linarith [hS1 0])
      have h' : ∀ t, S t / (1 - S t) = Real.exp (t / 2) * O₀ := h
      have hrepr : ∀ t, S t = 1 - (1 + Real.exp (t / 2) * O₀)⁻¹ := fun t => by
        have hne : 1 - S t ≠ 0 := by linarith [hS1 t]
        rw [← h' t]
        field_simp
        ring
      have hlim : Tendsto (fun t : ℝ => 1 + Real.exp (t / 2) * O₀) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 ((Real.tendsto_exp_atTop.comp
          (tendsto_id.atTop_div_const two_pos)).atTop_mul_const hO₀pos)
      have := (tendsto_inv_atTop_zero.comp hlim).const_sub 1
      norm_num at this
      refine this.congr fun t => ?_
      simp only [hrepr t]
    · push Not at hall
      have hfull : univ.filter (fun k => r x₀ ≤ r k) = univ := by
        ext k
        simp [hall k]
      rw [hfull]
      simp only [hsum]
      exact tendsto_const_nhds

/-! ### The plain gradient -/

-- A function with a negative derivative at `0` is smaller than at `0` just to the right of `0`.
private theorem eventually_lt_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (hd : d < 0) : ∀ᶠ s in 𝓝[>] 0, f s < f 0 := by
  have h1 := h.tendsto_slope_zero_right
  filter_upwards [h1.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with s hs hs0
  simp only [zero_add, smul_eq_mul] at hs
  have hs0' : (0 : ℝ) < s := hs0
  by_contra hc
  push Not at hc
  have : 0 ≤ s⁻¹ * (f s - f 0) := mul_nonneg (inv_nonneg.2 hs0'.le) (by linarith)
  linarith

/-- **In an example with three answers, along the mean rank-reward update of the plain gradient of
the logits, the probability of the best answer and the mean score both have a negative derivative.**
Take three answers with the scores $0$, $1/200$ and $1$ and the probabilities $\pi = (1/5, 3/4,
1/20)$, given as $\pi = \mathrm{softmax}(\theta)$ for logits $\theta$. Use the mean score-function
update $g(k) = \pi(k)(W_\pi(k) - 1/2)$ in logit coordinates, with win rates $W_\pi$ counting ties as
halves. Then:

1. $g = (-2/25, 9/160, 19/800)$;
2. the probabilities $\mathrm{softmax}(\theta + s g)$ have derivatives
   $(-859/40000, 693/32000, -29/160000)$ at $s = 0$;
3. the mean score $\sum_k \mathrm{softmax}(\theta + s g)(k) r(k)$ has derivative $-467/6400000$ at
   $s = 0$;
4. for every small enough $s > 0$, the probability of the best answer is below $1/20$ and the mean
   score is below its value $43/800$ at $s = 0$.

Source: derived here. Replacing the fitness of a group of samples by a function of their ranks,
together with natural-gradient steps, is used in D. Wierstra et al., *Natural Evolution Strategies*,
Journal of Machine Learning Research 15, 2014 (not read; unverified). -/
theorem plain_gradient_example {θ : Fin 3 → ℝ} (hθ : Real.softmax θ = ![1 / 5, 3 / 4, 1 / 20]) :
    (∀ k, ![1 / 5, 3 / 4, 1 / 20] k * (winRate ![0, 1 / 200, 1] ![1 / 5, 3 / 4, 1 / 20] k - 1 / 2)
      = ![-2 / 25, 9 / 160, 19 / 800] k) ∧
    (∀ k, HasDerivAt
      (fun s : ℝ => Real.softmax (θ + s • (![-2 / 25, 9 / 160, 19 / 800] : Fin 3 → ℝ)) k)
      (![-859 / 40000, 693 / 32000, -29 / 160000] k) 0) ∧
    HasDerivAt (fun s : ℝ => ∑ k,
      Real.softmax (θ + s • (![-2 / 25, 9 / 160, 19 / 800] : Fin 3 → ℝ)) k * ![0, 1 / 200, 1] k)
      (-467 / 6400000) 0 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      Real.softmax (θ + s • (![-2 / 25, 9 / 160, 19 / 800] : Fin 3 → ℝ)) 2 < 1 / 20 ∧
      ∑ k, Real.softmax (θ + s • (![-2 / 25, 9 / 160, 19 / 800] : Fin 3 → ℝ)) k *
        ![0, 1 / 200, 1] k < 43 / 800 := by
  set g : Fin 3 → ℝ := ![-2 / 25, 9 / 160, 19 / 800] with hg
  have hd : ∀ k, HasDerivAt (fun s : ℝ => Real.softmax (θ + s • g) k)
      (![-859 / 40000, 693 / 32000, -29 / 160000] k) 0 := fun k => by
    have h := Real.hasDerivAt_softmax_line θ g k
    rw [hθ] at h
    convert h using 1
    fin_cases k <;> simp [hg, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hm : HasDerivAt (fun s : ℝ => ∑ k, Real.softmax (θ + s • g) k * ![0, 1 / 200, 1] k)
      (-467 / 6400000) 0 := by
    have h := HasDerivAt.fun_sum (u := univ)
      (A := fun k s => Real.softmax (θ + s • g) k * ![0, 1 / 200, 1] k)
      fun k _ => (hd k).mul_const (![0, 1 / 200, 1] k)
    convert h using 1
    simp [Fin.sum_univ_three]
    norm_num
  refine ⟨fun k => ?_, hd, hm, ?_⟩
  · fin_cases k <;> simp [winRate, credit, Fin.sum_univ_three, hg] <;> norm_num
  · have h0 : ∀ k, Real.softmax (θ + (0 : ℝ) • g) k = ![1 / 5, 3 / 4, 1 / 20] k := fun k => by
      rw [zero_smul, add_zero, hθ]
    have e1 := eventually_lt_of_hasDerivAt (hd 2) (by norm_num)
    have e2 := eventually_lt_of_hasDerivAt hm (by norm_num)
    filter_upwards [e1, e2] with s h1 h2
    simp only [h0, Fin.sum_univ_three] at h1 h2
    norm_num at h1 h2 ⊢
    exact ⟨h1, by simpa [Fin.sum_univ_three] using h2⟩

end Cslib.MachineLearning.RankRewards
