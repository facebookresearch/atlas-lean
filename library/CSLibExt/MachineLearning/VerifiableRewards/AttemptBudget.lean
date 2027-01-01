/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spreading a budget of attempts over questions with a perfect verifier

Finitely many questions $q$ have weights $w_q \ge 0$. The attempts at a question are independent,
each right with probability $p_q \in [0, 1]$, and a question is solved when one of its attempts is
right, as a perfect verifier sees. With $k_q$ attempts at each question $q$, the weighted mean
number of solved questions is

$$S(k) = \sum_q w_q (1 - (1 - p_q)^{k_q}).$$

The attempt number $j + 1$ at $q$ adds the gain $w_q p_q (1 - p_q)^j$. If every attempt given has a
gain of at least a level $c$ and every next one a gain of at most $c$, then no allocation with the
same number of attempts solves more. Giving each attempt in turn to a question of largest next gain,
ties broken in any way, therefore maximizes $S$ after $t$ steps, for every $t$.

* `sum_solved_le_of_level`: for weights $w \ge 0$ and probabilities $0 \le p \le 1$, if every
  attempt given has a gain of at least $c$ and every next one a gain of at most $c$, then no
  allocation with the same number of attempts solves more.
* `greedy_isMax`: for weights $w \ge 0$ and probabilities $0 \le p \le 1$, the allocation that gives
  each attempt in turn to a question of largest next gain, ties broken in any way, uses $t$ attempts
  and solves at least as much as every allocation of $t$ attempts, after $t$ steps, for every $t$.

**Reading.** For two questions of weight $1$ with the probabilities $1/2$ and $1/100$ and a budget
of $4$ attempts, all the attempts at the easy question solve $15/16$ questions on average and are
best, while the equal split solves $7699/10000$ (tests).

## References

* B. Fox, *Discrete optimization via marginal analysis*, Management Science 13, 1966.
* C. Snell et al., *Scaling LLM Test-Time Compute Optimally Can be More Effective than Scaling Model
  Parameters*, ICLR, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AttemptBudget

open Finset

variable {Q : Type*} [Fintype Q]

-- the solved weight of one question is the sum of the gains of its attempts
private theorem solved_eq_sum_gains (w p : ℝ) (n : ℕ) :
    w * (1 - (1 - p) ^ n) = ∑ j ∈ range n, w * p * (1 - p) ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih]; ring

-- the gains of one question do not increase
private theorem gain_antitone {w p : ℝ} (hw : 0 ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j j' : ℕ}
    (h : j ≤ j') : w * p * (1 - p) ^ j' ≤ w * p * (1 - p) ^ j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) h)
    (mul_nonneg hw hp0)

-- one question: the change of its solved weight is at most c times the change of its attempts
private theorem solved_sub_le {w p : ℝ} (hw : 0 ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {b : ℕ} {c : ℝ}
    (hlast : 0 < b → c ≤ w * p * (1 - p) ^ (b - 1)) (hnext : w * p * (1 - p) ^ b ≤ c) (a : ℕ) :
    w * (1 - (1 - p) ^ a) - w * (1 - (1 - p) ^ b) ≤ c * ((a : ℝ) - b) := by
  rw [solved_eq_sum_gains, solved_eq_sum_gains]
  rcases le_total b a with hba | hab
  · rw [← sum_range_add_sum_Ico _ hba, add_sub_cancel_left]
    calc ∑ j ∈ Ico b a, w * p * (1 - p) ^ j ≤ ∑ _j ∈ Ico b a, c :=
          sum_le_sum fun j hj => (gain_antitone hw hp0 hp1 (mem_Ico.1 hj).1).trans hnext
      _ = c * ((a : ℝ) - b) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hba]; ring
  · rw [← sum_range_add_sum_Ico _ hab, sub_add_cancel_left]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have : a = 0 := by omega
      subst this
      simp
    · have hc := hlast hb
      have : ∑ _j ∈ Ico a b, c ≤ ∑ j ∈ Ico a b, w * p * (1 - p) ^ j :=
        sum_le_sum fun j hj => hc.trans (gain_antitone hw hp0 hp1 (by
          have := (mem_Ico.1 hj).2; omega))
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab] at this
      linarith

/-- **For weights $w \ge 0$ and probabilities $0 \le p \le 1$, if every attempt given has a gain of
at least $c$ and every next one a gain of at most $c$, then no allocation with the same number of
attempts solves more.** Let finitely many questions $q$ have weights $w_q \ge 0$ and numbers
$0 \le p_q \le 1$, and let $k$ be an allocation of $k_q$ attempts to each question $q$ and $c$ a
real number with $c \le w_q p_q (1 - p_q)^{k_q - 1}$ whenever $k_q \ge 1$ and
$w_q p_q (1 - p_q)^{k_q} \le c$ for every $q$. Then every allocation $k'$ with
$\sum_q k'_q = \sum_q k_q$ has
$\sum_q w_q (1 - (1 - p_q)^{k'_q}) \le \sum_q w_q (1 - (1 - p_q)^{k_q})$. When the attempts are
independent, each right with probability $p_q$, these sums are the weighted mean numbers of solved
questions.

Source: B. Fox, *Discrete optimization via marginal analysis*, Management Science 13, 1966, in
substance, for separable concave objectives. -/
theorem sum_solved_le_of_level {w p : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hp0 : ∀ q, 0 ≤ p q)
    (hp1 : ∀ q, p q ≤ 1) {k : Q → ℕ} {c : ℝ}
    (hlast : ∀ q, 0 < k q → c ≤ w q * p q * (1 - p q) ^ (k q - 1))
    (hnext : ∀ q, w q * p q * (1 - p q) ^ k q ≤ c) {k' : Q → ℕ} (hk : ∑ q, k' q = ∑ q, k q) :
    ∑ q, w q * (1 - (1 - p q) ^ k' q) ≤ ∑ q, w q * (1 - (1 - p q) ^ k q) := by
  have h := sum_le_sum fun q (_ : q ∈ univ) =>
    solved_sub_le (hw q) (hp0 q) (hp1 q) (hlast q) (hnext q) (k' q)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at h
  have hk' : (∑ q, (k' q : ℝ)) = ∑ q, (k q : ℝ) := by exact_mod_cast hk
  rw [hk', sub_self, mul_zero] at h
  linarith

/-- **For weights $w \ge 0$ and probabilities $0 \le p \le 1$, the allocation that gives each
attempt in turn to a question of largest next gain, ties broken in any way, solves at least as much
as every allocation of the same number of attempts, after $t$ steps, for every $t$.** Let finitely
many questions $q$ have weights $w_q \ge 0$ and numbers $0 \le p_q \le 1$, and let
$a_0 = 0, a_1, a_2, \dots$ be allocations such that each $a_{t+1}$ adds one attempt to a question
$q$ with $w_{q'} p_{q'} (1 - p_{q'})^{a_t(q')} \le w_q p_q (1 - p_q)^{a_t(q)}$ for every question
$q'$. Then for every $t$, $a_t$ uses $t$ attempts and every allocation $k'$ of $t$ attempts has
$\sum_q w_q (1 - (1 - p_q)^{k'_q}) \le \sum_q w_q (1 - (1 - p_q)^{a_t(q)})$.

Source: B. Fox, *Discrete optimization via marginal analysis*, Management Science 13, 1966, in
substance, for separable concave objectives. -/
theorem greedy_isMax [DecidableEq Q] {w p : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hp0 : ∀ q, 0 ≤ p q)
    (hp1 : ∀ q, p q ≤ 1) (a : ℕ → Q → ℕ) (h0 : a 0 = 0)
    (hstep : ∀ t, ∃ q, a (t + 1) = Function.update (a t) q (a t q + 1) ∧
      ∀ q', w q' * p q' * (1 - p q') ^ a t q' ≤ w q * p q * (1 - p q) ^ a t q) (t : ℕ) :
    ∑ q, a t q = t ∧ ∀ k' : Q → ℕ, ∑ q, k' q = t →
      ∑ q, w q * (1 - (1 - p q) ^ k' q) ≤ ∑ q, w q * (1 - (1 - p q) ^ a t q) := by
  -- every last gain is at least every next gain
  have inv : ∀ t, ∀ q q', 0 < a t q →
      w q' * p q' * (1 - p q') ^ a t q' ≤ w q * p q * (1 - p q) ^ (a t q - 1) := by
    intro t
    induction t with
    | zero => intro q q' hq; simp [h0] at hq
    | succ t ih =>
      obtain ⟨q₀, ha, hmax⟩ := hstep t
      intro q q' hq
      have hle : a t q' ≤ a (t + 1) q' := by
        rw [ha]; by_cases h : q' = q₀
        · subst h; simp
        · simp [Function.update_of_ne h]
      have hq'le := gain_antitone (hw q') (hp0 q') (hp1 q') hle
      by_cases hq₀ : q = q₀
      · subst hq₀
        rw [ha] at hq'le
        rw [ha, Function.update_self, Nat.add_sub_cancel]
        exact hq'le.trans (hmax q')
      · rw [ha, Function.update_of_ne hq₀] at hq ⊢
        rw [ha] at hq'le
        exact hq'le.trans (ih q q' hq)
  have hsum : ∀ t, ∑ q, a t q = t := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      obtain ⟨q₀, ha, -⟩ := hstep t
      rw [ha, Finset.sum_update_of_mem (mem_univ q₀), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase univ (a t) (mem_univ q₀)
      omega
  refine ⟨hsum t, fun k' hk' => ?_⟩
  obtain ⟨q₀, -, hmax⟩ := hstep t
  exact sum_solved_le_of_level hw hp0 hp1 (fun q hq => inv t q q₀ hq) hmax
    (by rw [hk', hsum t])

end Cslib.MachineLearning.VerifiableRewards.AttemptBudget
