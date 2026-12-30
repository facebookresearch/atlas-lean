/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.NormNum

/-!
# Hindsight optimization on the doors problem: mean payment $1/n$ against $\max(e, 1/n)$

A planner that does not know the future can score each first choice by the mean, over sampled
futures, of the best payment for a player who knows the future. On the doors problem this planner
fails when $1/n < e < 1$. A prize is behind one of $n \ge 1$ doors, each with probability $1/n$; the
first choice either takes a sure payment $e < 1$ or enters the room of doors and then opens one
door, which pays $1$ if it hides the prize and $0$ otherwise. For every nonempty finite family of
sampled futures, the hindsight score of entering is $1$ and that of taking is $e$, so the planner
enters; whatever door it then opens, its mean payment is $1/n$, while the largest mean payment of a
player who does not know the future is $\max(e, 1/n)$. For $e = 0.99$ and $n = 100$: $0.01$ against
$0.99$. The statements hold for every family of sampled futures, whatever law the samples are drawn
from.

**Setting.** A future is the door $w$ of the prize. A player who knows the future opens the door
$w$ after entering, so in hindsight entering pays $1$ and taking pays $e$. A policy of a player who
does not know the future is a first choice and a door, fixed without knowing $w$; its mean payment
is the mean over the $n$ equally likely futures. The decisions are made in turn, first choice then
door, with no observation of the future in between.

* `DoorChoice`, `doorPayment`: the two first choices and the payment of the doors problem.
* `hindsightBest`: the best payment for a player who knows the future, after a first choice.
* `hindsightScore`: the mean, over a finite family of sampled futures, of that best payment.
* `meanPayment`: the mean payment of a policy for a player who does not know the future.
* `hindsightScore_doors`: for $n \ge 1$ doors and every nonempty finite family of sampled futures,
  the hindsight score of entering is $1$ and that of taking is $e$.
* `meanPayment_doors`: for $n \ge 1$ doors with the prize uniform, taking has mean payment $e$,
  entering and opening any door has mean payment $1/n$, and the largest mean payment of a policy
  for a player who does not know the future is $\max(e, 1/n)$.
* `hindsight_doors`: for $e < 1$ and $n \ge 1$ doors with the prize uniform, and every nonempty
  finite family of sampled futures, every first choice of largest hindsight score is to enter, every
  policy that enters has mean payment $1/n$, and the largest mean payment of a policy for a player
  who does not know the future is $\max(e, 1/n)$.

**Reading.** With $e = 0.99$, the planner's mean payment is $1/n$: $0.5$, $0.1$ and $0.01$ for
$n = 2$, $10$ and $100$, while a player who does not know the future and takes the sure payment
gets $0.99$.

## References

* E. K. P. Chong, R. L. Givan and H. S. Chang, *A framework for simulation-based network control
  via hindsight optimization*, Proceedings of the 39th IEEE Conference on Decision and Control
  (2000).
* S. Yoon, A. Fern, R. Givan and S. Kambhampati, *Probabilistic planning via determinization in
  hindsight*, Proceedings of the 23rd AAAI Conference on Artificial Intelligence (2008).
* J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, Springer (1997),
  Chapter 4.
-/

@[expose] public section

namespace Cslib.Planning.HindsightOptimization

open MathlibExt.Probability.FiniteProbability (expectation sampleMean)

/-- **The two first choices of the doors problem: take the sure payment, or enter the room of
doors.**

Source: introduced here, as notation. -/
inductive DoorChoice where
  /-- Take the sure payment. -/
  | take
  /-- Enter the room of doors. -/
  | enter
  deriving DecidableEq

/-- **The payment of the doors problem: $e$ after taking, and after entering $1$ if the opened door
hides the prize, $0$ otherwise.** For a real $e$, a natural number $n$, a first choice, a door $d$
among $n$ doors and the door $w$ of the prize, the payment is $e$ if the first choice is to take,
whatever $d$ and $w$, and if it is to enter, $1$ when $d = w$ and $0$ otherwise.

Source: introduced here, as notation. -/
def doorPayment (e : ℝ) {n : ℕ} : DoorChoice → Fin n → Fin n → ℝ
  | .take, _, _ => e
  | .enter, d, w => if d = w then 1 else 0

/-- **The best payment for a player who knows the future, after a first choice.** For a real $e$, a
natural number $n$, a first choice $c$ and the door $w$ of the prize, the supremum over the $n$
doors $d$ of the payment of $c$, $d$ and $w$: the payment of a player who chooses the door knowing
$w$. With no door, $n = 0$, it is the supremum of the empty set of reals, $0$ in Lean.

Source: introduced here, as notation. -/
noncomputable def hindsightBest (e : ℝ) {n : ℕ} (c : DoorChoice) (w : Fin n) : ℝ :=
  ⨆ d : Fin n, doorPayment e c d w

/-- **The hindsight score of a first choice: the mean, over sampled futures, of the best payment for
a player who knows the future.** For a real $e$, a natural number $n$, a finite family $S$ of
sampled futures, each a door among $n$ doors, and a first choice $c$, the mean over the members
$S_k$ of the family of the best payment after $c$ for a player who knows that the prize is behind
$S_k$. The mean divides the sum by the number of samples, so for an empty family it is $0$, as
$x / 0 = 0$ in Lean.

Source: the score of hindsight optimization of E. K. P. Chong, R. L. Givan and H. S. Chang, *A
framework for simulation-based network control via hindsight optimization*, Proceedings of the 39th
IEEE Conference on Decision and Control (2000), for the doors problem. -/
noncomputable def hindsightScore (e : ℝ) {n : ℕ} {ι : Type*} [Fintype ι] (S : ι → Fin n)
    (c : DoorChoice) : ℝ :=
  sampleMean fun k => hindsightBest e c (S k)

/-- **The mean payment of a policy for a player who does not know the future, the prize uniform on
the doors.** For a real $e$, a natural number $n$, a first choice $c$ and a door $d$, both fixed
without knowing the door $w$ of the prize, the sum over the $n$ doors $w$ of $1/n$ times the payment
of $c$, $d$ and $w$. For $n = 0$ it is the empty sum $0$.

Source: introduced here, as notation. -/
noncomputable def meanPayment (e : ℝ) (n : ℕ) (c : DoorChoice) (d : Fin n) : ℝ :=
  expectation (fun _ : Fin n => (n : ℝ)⁻¹) (doorPayment e c d)

-- In hindsight, entering pays `1`: the player who knows the future opens the door of the prize.
private theorem hindsightBest_enter (e : ℝ) {n : ℕ} (w : Fin n) : hindsightBest e .enter w = 1 := by
  have : Nonempty (Fin n) := ⟨w⟩
  refine le_antisymm (ciSup_le fun d => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) w ?_)
  · change (if d = w then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  · change (1 : ℝ) ≤ if w = w then 1 else 0
    exact le_of_eq (ite_eq_left rfl).symm

-- In hindsight, taking pays the sure payment.
private theorem hindsightBest_take (e : ℝ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n) :
    hindsightBest e .take w = e := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ciSup_const

/-- **On the doors problem with $n \ge 1$ doors, for every nonempty finite family of sampled
futures, the hindsight score of entering is $1$ and that of taking is $e$.** For every real $e$,
every natural number $n \ge 1$ and every nonempty finite family $S$ of sampled futures, each a door
among the $n$ doors:

1. the mean over $S$ of the best payment after entering for a player who knows the future is $1$;
2. the mean over $S$ of the best payment after taking for a player who knows the future is $e$.

Source: derived here, with its proof. -/
theorem hindsightScore_doors (e : ℝ) {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : ι → Fin n) : hindsightScore e S .enter = 1 ∧ hindsightScore e S .take = e := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · simp only [hindsightScore, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
      hindsightBest_enter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hc
  · simp only [hindsightScore, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
      hindsightBest_take e hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- **On the doors problem with $n \ge 1$ doors and the prize uniform, for a player who does not
know the future, taking has mean payment $e$, entering has mean payment $1/n$ whatever door is
opened, and the largest mean payment of a policy is $\max(e, 1/n)$.** For every real $e$ and every
natural number $n \ge 1$, with the prize behind each of the $n$ doors with probability $1/n$:

1. for every door $d$, the policy that takes the sure payment has mean payment $e$;
2. for every door $d$, the policy that enters and opens $d$ has mean payment $1/n$;
3. every policy has mean payment at most $\max(e, 1/n)$;
4. some policy has mean payment $\max(e, 1/n)$.

Source: derived here, with its proof. -/
theorem meanPayment_doors (e : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ d, meanPayment e n .take d = e) ∧ (∀ d, meanPayment e n .enter d = 1 / n) ∧
    (∀ c d, meanPayment e n c d ≤ max e (1 / n)) ∧ ∃ c d, meanPayment e n c d = max e (1 / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htake : ∀ d, meanPayment e n .take d = e := by
    intro d
    simp only [meanPayment, MathlibExt.Probability.FiniteProbability.expectation, doorPayment,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have henter : ∀ d, meanPayment e n .enter d = 1 / n := by
    intro d
    simp only [meanPayment, MathlibExt.Probability.FiniteProbability.expectation, doorPayment,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [one_div]
  refine ⟨htake, henter, fun c d => ?_, ?_⟩
  · cases c
    · rw [htake]
      exact le_max_left _ _
    · rw [henter]
      exact le_max_right _ _
  · rcases le_total (1 / (n : ℝ)) e with h | h
    · exact ⟨.take, ⟨0, by omega⟩, by rw [htake, max_eq_left h]⟩
    · exact ⟨.enter, ⟨0, by omega⟩, by rw [henter, max_eq_right h]⟩

/-- **On the doors problem with $e < 1$ and $n \ge 1$ doors, the prize uniform, for every nonempty
finite family of sampled futures, the planner that maximizes the hindsight score enters, and then
has mean payment $1/n$ whatever door it opens, while the largest mean payment of a player who does
not know the future is $\max(e, 1/n)$.** For every real $e < 1$, every natural number $n \ge 1$,
with the prize behind each of the $n$ doors with probability $1/n$, and every nonempty finite family
$S$ of sampled futures:

1. every first choice whose hindsight score over $S$ is at least that of every first choice is to
   enter;
2. for every door $d$, the policy that enters and opens $d$ has mean payment $1/n$;
3. every policy of a player who does not know the future has mean payment at most $\max(e, 1/n)$;
4. some such policy has mean payment $\max(e, 1/n)$.

Source: the planner is hindsight optimization, of E. K. P. Chong, R. L. Givan and H. S. Chang, *A
framework for simulation-based network control via hindsight optimization*, Proceedings of the 39th
IEEE Conference on Decision and Control (2000), and S. Yoon, A. Fern, R. Givan and S. Kambhampati,
*Probabilistic planning via determinization in hindsight*, Proceedings of the 23rd AAAI Conference
on Artificial Intelligence (2008). Derived here: its choice and its mean payment on the doors
problem. -/
theorem hindsight_doors {e : ℝ} (he : e < 1) {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    [Nonempty ι] (S : ι → Fin n) :
    (∀ c, (∀ c', hindsightScore e S c' ≤ hindsightScore e S c) → c = .enter) ∧
    (∀ d, meanPayment e n .enter d = 1 / n) ∧
    (∀ c d, meanPayment e n c d ≤ max e (1 / n)) ∧ ∃ c d, meanPayment e n c d = max e (1 / n) := by
  obtain ⟨hen, hta⟩ := hindsightScore_doors e hn S
  obtain ⟨-, h2, h3, h4⟩ := meanPayment_doors e hn
  refine ⟨fun c hc => ?_, h2, h3, h4⟩
  cases c
  · have := hc .enter
    rw [hen, hta] at this
    exact absurd he (not_lt.2 this)
  · rfl

end Cslib.Planning.HindsightOptimization
