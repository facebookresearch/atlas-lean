/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineGradientDescentAnytime
import MathlibExt.Probability.Statistics.FunctionalDelta
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.Chebyshev

/-!
# Recommending a list: examination weights and cumulative errors

A list of $L$ items is shown to a user, who reads it from the top and stops at the first item they
like; item $a$ is liked with probability $w(a) \in [0, 1]$, independently. For a list $A = (a_0,
\dots, a_{L-1})$ of distinct items the probability of success is $f(A) = 1 - \prod_i (1 - w(a_i))$,
and position $i$ is read with probability $e_i(A) = \prod_{j < i} (1 - w(a_j))$. The learner sees
only the items that were read.

* `optimistic_list`: let $w(a) \in [0, 1]$ and $u(a) \ge w(a)$ for every item, and let $A$ be a list
  whose items have upper bounds $u$ at least that of every item outside it, in any order. Then for
  every list $B$ of $L$ distinct items, $f(B) - f(A) \le \sum_i e_i(A) (u(a_i) - w(a_i))$. The list
  $A$ may have repetitions, in which case $f(A)$ and $e_i(A)$ denote the same product formulas and
  need not be probabilities of success and examination in the item-wise model.
* `cascade_total` (finitely many items $K$, any sequence of lists): in round $t$ the list $A_t$
  is read up to position $k_t$, with distinct items at the positions read, and $n_t(a)$ is the
  number of earlier rounds in which $a$ was read. If $C \ge 0$ and, at every position read,
  $u_t(a) - w(a) \le 1$, and $u_t(a) - w(a) \le C / \sqrt{n_t(a)}$ when $n_t(a) \ge 1$, then the
  errors at the positions read add up to at most $K + 2 C \sqrt{K \sum_t k_t}$ over $T$ rounds.

The last bound uses $\sum_t k_t$, an upper bound on the number $\sum_t \min(k_t,L)$ of positions
read.

## Implementation notes

For two lists, $f(B) - f(A) = \sum_i e_i(A) (w(b_i) - w(a_i)) \prod_{j > i} (1 - w(b_j))$, the
telescoping identity for a difference of products. For the optimistic list, the success of $B$ does
not depend on its order, so $B$ may be permuted: an item of $B$ that is also in $A$ is put at a
position where $A$ holds the same item, and the other items of $B$, which lie outside $A$, have
$w(b) \le u(b) \le u(a_i)$ at every position; then each term of the identity is at most
$e_i(A) (u(a_i) - w(a_i))$, since the last product lies in $[0, 1]$. For the total, the errors are
summed item by item: along the rounds in which an item is read, its count runs through
$0, 1, 2, \dots$, so an item read $N$ times contributes at most
$1 + C \sum_{m = 1}^{N - 1} m^{-1/2} \le 1 + 2 C \sqrt{N}$, and the Cauchy–Schwarz inequality over
the items concludes.

## References

* B. Kveton, Cs. Szepesvári, Z. Wen and A. Ashkan, *Cascading Bandits: Learning to Rank in the
  Cascade Model*, ICML 2015 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.CascadingLists

open Finset

variable {α : Type*} {L : ℕ}

/-- **Success probability for a list of distinct items with independent likes.** Let $w$ assign a
real number to every item, and let $A = (a_0, \dots, a_{L-1})$ be a list of $L$ items. Then $f(A) =
1 - \prod_{i < L} (1 - w(a_i))$; when the items of $A$ are distinct and each $w(a) \in [0, 1]$ is
the probability that the user likes $a$, independently, it is the probability that the user likes
some item of $A$.

Source: the cascade model of B. Kveton, Cs. Szepesvári, Z. Wen and A. Ashkan, *Cascading Bandits:
Learning to Rank in the Cascade Model*, ICML 2015 (not read; unverified), which studies the regret
of showing the items with the largest upper confidence bounds. -/
noncomputable def success (w : α → ℝ) (A : Fin L → α) : ℝ := 1 - ∏ p, (1 - w (A p))

/-- **Examination probability for a list of distinct items with independent likes.** Let $w$ assign
a real number to every item and let $A = (a_0, \dots, a_{L-1})$ be a list. For a position $i < L$,
$e_i(A) = \prod_{j < i} (1 - w(a_j))$, which is $1$ for $i = 0$; when the items of $A$ are distinct,
the user likes them independently with probabilities $w(a) \in [0, 1]$ and reads from the top until
the first item liked, it is the probability that position $i$ is read.

Source: the cascade model of B. Kveton, Cs. Szepesvári, Z. Wen and A. Ashkan, *Cascading Bandits:
Learning to Rank in the Cascade Model*, ICML 2015 (not read; unverified), which studies the regret
of showing the items with the largest upper confidence bounds. -/
noncomputable def examined (w : α → ℝ) (A : Fin L → α) (p : Fin L) : ℝ :=
  ∏ j ∈ univ.filter (· < p), (1 - w (A j))

-- The success of two lists, position by position: `f(B) - f(A)` is the sum over the positions
-- `i` of `e_i(A) (w(b_i) - w(a_i)) ∏_{j > i} (1 - w(b_j))`.
private theorem success_sub_success (w : α → ℝ) (A B : Fin L → α) :
    success w B - success w A = ∑ p, examined w A p * (w (B p) - w (A p)) *
      ∏ j ∈ univ.filter (p < ·), (1 - w (B j)) := by
  have h := MathlibExt.Probability.Statistics.FunctionalDelta.prod_sub_prod_eq_sum univ
    (fun j => 1 - w (B j)) (fun j => 1 - w (A j))
  simp only [success, examined]
  rw [sub_sub_sub_cancel_left, ← neg_sub (∏ p, (1 - w (B p))), h, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

/-- **An examination-weighted upper bound for an optimistic list against an equally long list of
distinct items.** Let $w(a) \in [0, 1]$ and $u(a) \ge w(a)$ for every item $a$. For a list $A =
(a_0, \dots, a_{L-1})$ let $f(A) = 1 - \prod_i (1 - w(a_i))$ and $e_i(A) = \prod_{j < i} (1 -
w(a_j))$. Assume that $u(b) \le u(a_i)$ for every position $i$ and every item $b$ not in $A$. Then
for every list $B = (b_0, \dots, b_{L-1})$ of $L$ distinct items, $$f(B) - f(A) \le \sum_{i < L}
e_i(A) \bigl(u(a_i) - w(a_i)\bigr).$$

Source: For a list of distinct items compared with an optimal list, the matching argument and the
regret bound weighted by examination probabilities are from B. Kveton, Cs. Szepesvári, Z. Wen and A.
Ashkan, *Cascading Bandits: Learning to Rank in the Cascade Model*, ICML 2015 (not read;
unverified). The stated inequality with an arbitrary distinct comparison list and possible
repetitions in the selected list is derived here. -/
theorem optimistic_list {w u : α → ℝ} (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (hu : ∀ a, w a ≤ u a)
    {A B : Fin L → α} (hB : Function.Injective B)
    (htop : ∀ p b, b ∉ Set.range A → u b ≤ u (A p)) :
    success w B - success w A ≤ ∑ p, examined w A p * (u (A p) - w (A p)) := by
  classical
  -- Pair each position of `B` with a position of `A` whose upper bound covers it.
  let g : {j // B j ∈ Set.range A} → Fin L := fun j => Classical.choose j.2
  have hg : ∀ j, A (g j) = B j := fun j => Classical.choose_spec j.2
  have hginj : Function.Injective g := fun j₁ j₂ h =>
    Subtype.ext (hB (by rw [← hg j₁, ← hg j₂, h]))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : {j // B j ∈ Set.range A} => (j : Fin L)) g
    Subtype.val_injective hginj
  have hpair : ∀ j, w (B j) ≤ u (A (τ j)) := by
    intro j
    by_cases hj : B j ∈ Set.range A
    · have := hτ ⟨j, hj⟩
      simp only at this
      rw [this, hg]
      exact hu _
    · exact (hu _).trans (htop _ _ hj)
  -- The success of `B` does not depend on its order.
  set B' : Fin L → α := fun p => B (τ.symm p) with hB'
  have hsucc : success w B' = success w B := by
    simp only [success, hB']
    rw [Equiv.prod_comp τ.symm (fun j => 1 - w (B j))]
  have hpair' : ∀ p, w (B' p) ≤ u (A p) := fun p => by
    have := hpair (τ.symm p)
    rwa [Equiv.apply_symm_apply] at this
  rw [← hsucc, success_sub_success]
  refine sum_le_sum fun p _ => ?_
  have he : 0 ≤ examined w A p := prod_nonneg fun j _ => sub_nonneg.2 (hw _).2
  have hP0 : 0 ≤ ∏ j ∈ univ.filter (p < ·), (1 - w (B' j)) :=
    prod_nonneg fun j _ => sub_nonneg.2 (hw _).2
  have hP1 : ∏ j ∈ univ.filter (p < ·), (1 - w (B' j)) ≤ 1 :=
    prod_le_one₀ (fun j _ => sub_nonneg.2 (hw _).2) fun j _ => by linarith [(hw (B' j)).1]
  have hd : 0 ≤ u (A p) - w (A p) := sub_nonneg.2 (hu _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  calc (w (B' p) - w (A p)) * ∏ j ∈ univ.filter (p < ·), (1 - w (B' j))
      ≤ (u (A p) - w (A p)) * ∏ j ∈ univ.filter (p < ·), (1 - w (B' j)) :=
        mul_le_mul_of_nonneg_right (by linarith [hpair' p]) hP0
    _ ≤ u (A p) - w (A p) := mul_le_of_le_one_right hd hP1

/-! ### Many rounds -/

section Rounds

variable [DecidableEq α]

/-- **Items read in a round.** Let $A_t = (a_{t,0}, \dots, a_{t,L-1})$ be the list shown in round
$t$ and $k_t$ a natural number. The items read in round $t$ are the $a_{t,i}$ with $i < k_t$, all
the items of the list when $k_t \ge L$.

Source: The observed prefix is from the cascade model of B. Kveton, Cs. Szepesvári, Z. Wen and A.
Ashkan, *Cascading Bandits: Learning to Rank in the Cascade Model*, ICML 2015 (not read;
unverified). Here its length is supplied separately. -/
def reads (A : ℕ → Fin L → α) (k : ℕ → ℕ) (t : ℕ) : Finset α :=
  (univ.filter fun p : Fin L => (p : ℕ) < k t).image (A t)

/-- **Number of earlier rounds in which an item was read.** Let $A_s = (a_{s,0}, \dots, a_{s,L-1})$
be the list shown in round $s$ and $k_s$ a natural number. For an item $a$ and $t \in \mathbb{N}$,
$n_t(a)$ is the number of rounds $s < t$ in which $a = a_{s,i}$ for some $i < k_s$.

Source: The count of observations of an item is used by B. Kveton, Cs. Szepesvári, Z. Wen and A.
Ashkan, *Cascading Bandits: Learning to Rank in the Cascade Model*, ICML 2015 (not read;
unverified). Here the count is taken before the current round. -/
def count (A : ℕ → Fin L → α) (k : ℕ → ℕ) (t : ℕ) (a : α) : ℕ :=
  ((range t).filter fun s => a ∈ reads A k s).card

-- The bound used for a read: `1` for the first read, `C / √m` after `m ≥ 1` reads.
private noncomputable def φ (C : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else C / √(m : ℝ)

-- Along the rounds where an item is read, its count runs through `0, 1, 2, …`.
private lemma sum_reads_φ (A : ℕ → Fin L → α) (k : ℕ → ℕ) (C : ℝ) (a : α) (T : ℕ) :
    ∑ t ∈ range T, (if a ∈ reads A k t then φ C (count A k t a) else 0) =
      ∑ m ∈ range (count A k T a), φ C m := by
  induction T with
  | zero => simp [count]
  | succ T ih =>
    rw [sum_range_succ, ih]
    have hc : count A k (T + 1) a =
        count A k T a + (if a ∈ reads A k T then 1 else 0) := by
      simp only [count, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    rw [hc]
    split_ifs
    · rw [sum_range_succ]
    · simp

-- `∑_{m < N} φ(m) ≤ 1 + 2 C √N`.
private lemma sum_φ_le {C : ℝ} (hC : 0 ≤ C) (N : ℕ) :
    ∑ m ∈ range N, φ C m ≤ 1 + 2 * C * √(N : ℝ) := by
  rcases N with _ | N
  · simp only [range_zero, sum_empty]
    positivity
  rw [sum_range_succ']
  simp only [φ, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have h := OnlineGradientDescentAnytime.ogd_inv_sqrt_sum_le N
  have hs : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have e : ∑ m ∈ range N, C / √((m : ℝ) + 1) = C * ∑ m ∈ range N, 1 / √((m : ℝ) + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h hC]

/-- **Over many rounds, only the positions read count.** Let the items form a finite set of $K$
elements, let $w$ assign a real number to every item, let $C \ge 0$, and for each round $t$ let
$A_t = (a_{t,0}, \dots, a_{t,L-1})$ be a list, $k_t \in \mathbb{N}$, and $u_t$ assign a real number
to every item. Say that $a$ is read in round $t$ if $a = a_{t,i}$ for some $i < k_t$, and let
$n_t(a)$ be the number of rounds $s < t$ in which $a$ is read. Assume, for every round $t < T$, that
the items $a_{t,i}$ with $i < k_t$ are distinct, and that for every item $a$ read in round $t$,

1. $u_t(a) - w(a) \le 1$, and
2. $u_t(a) - w(a) \le C / \sqrt{n_t(a)}$ if $n_t(a) \ge 1$.

Then
$$\sum_{t < T} \sum_{i < \min(k_t, L)} \bigl(u_t(a_{t,i}) - w(a_{t,i})\bigr) \le
  K + 2 C \sqrt{K \sum_{t < T} k_t}.$$

Source: derived here, in the cascade model of B. Kveton, Cs. Szepesvári, Z. Wen and A. Ashkan,
*Cascading Bandits: Learning to Rank in the Cascade Model*, ICML 2015 (not read; unverified), which
studies the regret of showing the items with the largest upper confidence bounds. -/
theorem cascade_total [Fintype α] {C : ℝ} (hC : 0 ≤ C) {T : ℕ} {A : ℕ → Fin L → α}
    {k : ℕ → ℕ} (hA : ∀ t < T, Set.InjOn (A t) {p | (p : ℕ) < k t}) {w : α → ℝ}
    {u : ℕ → α → ℝ} (hone : ∀ t < T, ∀ a ∈ reads A k t, u t a - w a ≤ 1)
    (hconf : ∀ t < T, ∀ a ∈ reads A k t, 1 ≤ count A k t a →
      u t a - w a ≤ C / √(count A k t a)) :
    ∑ t ∈ range T, ∑ p ∈ univ.filter (fun p : Fin L => (p : ℕ) < k t),
        (u t (A t p) - w (A t p)) ≤
      Fintype.card α + 2 * C * √(Fintype.card α * ∑ t ∈ range T, k t) := by
  -- Sum over the items read rather than over the positions read.
  have hpos : ∀ t ∈ range T, ∑ p ∈ univ.filter (fun p : Fin L => (p : ℕ) < k t),
      (u t (A t p) - w (A t p)) ≤ ∑ a, (if a ∈ reads A k t then φ C (count A k t a) else 0) := by
    intro t ht
    have htT := mem_range.1 ht
    rw [← sum_image (s := univ.filter fun p : Fin L => (p : ℕ) < k t)
      (f := fun a => u t a - w a) (g := A t) fun x hx y hy hxy => hA t htT (by simpa using hx)
        (by simpa using hy) hxy, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun a ha => ?_
    simp only [φ]
    split_ifs with h0
    · exact hone t htT a ha
    · exact hconf t htT a ha (Nat.one_le_iff_ne_zero.2 h0)
  refine (sum_le_sum hpos).trans ?_
  rw [sum_comm]
  simp only [sum_reads_φ]
  -- Each item contributes at most `1 + 2 C √N_a`.
  refine (sum_le_sum fun a _ => sum_φ_le hC (count A k T a)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
  gcongr
  -- Cauchy–Schwarz, and the total number of reads is at most `∑ k t`.
  have hcs : (∑ a : α, √(count A k T a : ℝ)) ^ 2 ≤
      Fintype.card α * ∑ a : α, (count A k T a : ℝ) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α))
      (f := fun a => √(count A k T a : ℝ))
    simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using this
  have htot : ∑ a : α, (count A k T a : ℝ) ≤ ∑ t ∈ range T, (k t : ℝ) := by
    have e : ∑ a : α, (count A k T a : ℝ) = ∑ t ∈ range T, ((reads A k t).card : ℝ) := by
      simp only [count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp
    rw [e]
    refine sum_le_sum fun t _ => ?_
    have h1 : (reads A k t).card ≤ (univ.filter fun p : Fin L => (p : ℕ) < k t).card :=
      card_image_le
    have h2 : (univ.filter fun p : Fin L => (p : ℕ) < k t).card ≤ k t := by
      have := card_le_card_of_injOn (fun p : Fin L => (p : ℕ))
        (s := univ.filter fun p : Fin L => (p : ℕ) < k t) (t := range (k t))
        (fun p hi => by simpa using hi) (fun p _ j _ h => Fin.ext h)
      simpa using this
    exact_mod_cast h1.trans h2
  push_cast
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)))

end Rounds

end Cslib.MachineLearning.Bandit.CascadingLists
