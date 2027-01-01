/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The naive shuffle is not uniform

Is it enough to swap every position of a deck with a random position? In the naive shuffle of
$n \ge 1$ cards, each of $n$ steps swaps position $t$ with a position drawn uniformly from all $n$,
the draws independent: step $t = 0, \dots, n - 1$ exchanges the cards at positions $t$ and $d_t$,
where $d_0, \dots, d_{n-1}$ are independent uniform draws from the $n$ positions, so that the $n^n$
draw sequences are equally likely. The card that starts at position $0$ ends at each position with
probability $1/n$. The card that starts last, at position $n - 1$, ends at position $j < n - 1$ with
probability
$$
\frac{1}{n}\left(\left(\frac{n-1}{n}\right)^{n-1-j} + \left(\frac{n-1}{n}\right)^{n-1}\right),
$$
and at position $n - 1$ with probability $1/n$. So for $n \ge 3$ the deck after the shuffle is not
uniformly distributed on the $n!$ orders.

**Setting.** A deck of $n$ cards is a permutation $\sigma$ of the positions $0, \dots, n - 1$:
position $j$ holds the card $\sigma(j)$, and card $c$ starts at position $c$. The deck after the
shuffle is the product of the transpositions $(t\ d_t)$ for $t = 0, \dots, n - 1$, in this order.

* `naiveShuffle`: the deck after the naive shuffle with draws $d$.
* `first_card_uniform`: for $n \ge 1$, the card that starts at position $0$ ends at each position
  with probability $1/n$.
* `last_card`: for $n \ge 1$, the card that starts last ends at position $j < n - 1$ with the
  probability above, and at position $n - 1$ with probability $1/n$.
* `not_uniform`: for $n \ge 3$, the deck after the naive shuffle is not uniformly distributed on
  the $n!$ orders.

## References

* D. P. Robbins and E. D. Bolker, *The bias of three pseudo-random shuffles*, Aequationes
  Mathematicae 22 (1981).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.NaiveShuffle

open PMF

/-- **The deck after the naive shuffle, in which each of $n$ steps swaps position $t$ with a
position drawn uniformly from all $n$, the draws independent.** For $n$ cards and draws
$d : \{0, \dots, n - 1\} \to \{0, \dots, n - 1\}$, the permutation
$(0\ d_0)(1\ d_1)\cdots(n-1\ d_{n-1})$ of the positions, a product of transpositions in this order:
step $t$ exchanges the cards at positions $t$ and $d_t$, and position $j$ holds the card $\sigma(j)$
at the end, card $c$ starting at position $c$. A transposition $(t\ t)$ is the identity; for $n = 0$
the deck is empty.

Source: the shuffle studied in D. P. Robbins and E. D. Bolker, *The bias of three pseudo-random
shuffles*, Aequationes Mathematicae 22 (1981). -/
def naiveShuffle {n : ℕ} (d : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  (List.ofFn fun t => Equiv.swap t (d t)).prod

variable {n : ℕ}

/-! ### Counting draws -/

-- The deck after the first `k` steps, with draws `d`.
private def deck (k : ℕ) (hk : k ≤ n) (d : Fin k → Fin n) : Equiv.Perm (Fin n) :=
  (List.ofFn fun t : Fin k => Equiv.swap (Fin.castLE hk t) (d t)).prod

-- No step: the deck is in its first order.
private theorem deck_zero (d : Fin 0 → Fin n) : deck 0 (Nat.zero_le n) d = 1 := by
  simp [deck]

-- One more step exchanges the cards at positions `k` and the new draw.
private theorem deck_snoc (k : ℕ) (hk : k + 1 ≤ n) (d : Fin k → Fin n) (x : Fin n) :
    deck (k + 1) hk (Fin.snoc d x) = deck k (by omega) d * Equiv.swap ⟨k, hk⟩ x := by
  simp only [deck, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

-- The naive shuffle is the deck after all `n` steps.
private theorem naiveShuffle_eq (d : Fin n → Fin n) : naiveShuffle d = deck n le_rfl d := rfl

-- The number of draw sequences of `k` steps that leave card `c` at position `j`.
private def count (k : ℕ) (hk : k ≤ n) (c j : Fin n) : ℕ :=
  (Finset.univ.filter fun d : Fin k → Fin n => deck k hk d j = c).card

-- Before any step, card `c` is at position `c`.
private theorem count_zero (c j : Fin n) :
    count 0 (Nat.zero_le n) c j = if j = c then 1 else 0 := by
  unfold count
  split_ifs with h
  · simp [deck_zero, h]
  · simp [deck_zero, h]

-- Every draw sequence leaves card `c` at exactly one position.
private theorem sum_count (k : ℕ) (hk : k ≤ n) (c : Fin n) :
    ∑ j, count k hk c j = n ^ k := by
  simp only [count, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ d : Fin k → Fin n, (∑ j, if deck k hk d j = c then 1 else 0) = 1 := fun d => by
    simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, mul_one]

-- One more step: split the draw sequences by their last draw.
private theorem count_succ (k : ℕ) (hk : k + 1 ≤ n) (c j : Fin n) :
    count (k + 1) hk c j = ∑ x, count k (by omega) c (Equiv.swap ⟨k, hk⟩ x j) := by
  simp only [count, Finset.card_filter]
  rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.snocEquiv_apply, deck_snoc, Equiv.Perm.mul_apply]

-- A sum over the positions with one exceptional position.
private theorem sum_ite_eq_mul (j : Fin n) (A B : ℕ) :
    (∑ x : Fin n, if x = j then A else B) = A + (n - 1) * B := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left (rfl : j = j)]
  rw [Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, smul_eq_mul]

-- One more step: card `c` is at position `k` for `n ^ k` draw sequences, and elsewhere it
-- stays or comes from position `k`.
private theorem count_step (k : ℕ) (hk : k + 1 ≤ n) (c j : Fin n) :
    count (k + 1) hk c j = if j = ⟨k, hk⟩ then n ^ k
      else count k (by omega) c ⟨k, hk⟩ + (n - 1) * count k (by omega) c j := by
  rw [count_succ]
  split_ifs with h
  · subst h
    simp only [Equiv.swap_apply_left]
    exact sum_count k _ c
  · rw [← sum_ite_eq_mul j]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = j
    · subst hx
      rw [Equiv.swap_apply_right, ite_eq_left rfl]
    · rw [Equiv.swap_apply_of_ne_of_ne h (Ne.symm hx), ite_eq_right hx]

/-! ### The two cards -/

-- The card that starts at position `0` is at each position for `n ^ k` draw sequences of
-- `k + 1` steps.
private theorem count_first (c : Fin n) (hc : (c : ℕ) = 0) :
    ∀ k (hk : k + 1 ≤ n) (j : Fin n), count (k + 1) hk c j = n ^ k := by
  intro k
  induction k with
  | zero =>
    intro hk j
    rw [count_step, count_zero, count_zero]
    split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]
  | succ k ih =>
    intro hk j
    rw [count_step, ih, ih]
    split_ifs
    · rfl
    · have : 1 ≤ n := by omega
      calc n ^ k + (n - 1) * n ^ k = (n - 1 + 1) * n ^ k := by ring
        _ = n ^ (k + 1) := by rw [Nat.sub_add_cancel this, pow_succ, mul_comm]

-- The card that starts last, after `k ≤ n - 1` steps.
private theorem count_last (c : Fin n) (hc : (c : ℕ) = n - 1) :
    ∀ k (hk : k ≤ n - 1) (j : Fin n), count k (by omega) c j =
      if (j : ℕ) < k then (n - 1) ^ (k - 1 - j) * n ^ (j : ℕ)
      else if j = c then (n - 1) ^ k else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk j
    rw [count_zero]
    simp
  | succ k ih =>
    intro hk j
    have hkc : (⟨k, by omega⟩ : Fin n) ≠ c := fun e => by
      rw [← e] at hc
      simp at hc
      omega
    have h0 : count k (by omega) c ⟨k, by omega⟩ = 0 := by
      rw [ih (by omega)]
      simp [hkc]
    rw [count_step k (by omega), h0, zero_add, ih (by omega)]
    by_cases hj : j = ⟨k, by omega⟩
    · subst hj
      simp
    · have hj' : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
      rw [ite_eq_right hj]
      by_cases hlt : (j : ℕ) < k
      · rw [ite_eq_left hlt, ite_eq_left (show (j : ℕ) < k + 1 by omega), ← mul_assoc,
          ← pow_succ', show k - 1 - (j : ℕ) + 1 = k + 1 - 1 - j by omega]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬ (j : ℕ) < k + 1 by omega)]
        split_ifs
        · rw [pow_succ']
        · rw [mul_zero]

-- The probability of an event under uniform draws is the number of its draw sequences over
-- `n ^ n`.
private theorem prob_eq [NeZero n] (P : (Fin n → Fin n) → Prop) [DecidablePred P] :
    ((uniformFintype (Fin n → Fin n)).toOuterMeasure {d | P d}).toReal =
      ((Finset.univ.filter P).card : ℝ) / (n : ℝ) ^ n := by
  rw [toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div, Fintype.card_fun,
    Fintype.card_fin, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Fintype.card_subtype, Set.mem_ofPred_eq, Nat.cast_pow]

-- The probability that position `j` holds card `c` after the shuffle, as a count.
private theorem prob_count [NeZero n] (c j : Fin n) :
    ((uniformFintype (Fin n → Fin n)).toOuterMeasure {d | naiveShuffle d j = c}).toReal =
      (count n le_rfl c j : ℝ) / (n : ℝ) ^ n := by
  rw [prob_eq]
  rfl

-- `2 m ^ m < (m + 1) ^ m` for `m ≥ 2`.
private theorem two_mul_pow_lt (k : ℕ) : 2 * (k + 2) ^ (k + 2) < (k + 3) ^ (k + 2) := by
  have h := pow_add_mul_le_add_pow (a := k + 2) (b := 1) (by positivity) (by positivity) (k + 1)
  simp only [Nat.add_sub_cancel, mul_one, show k + 2 + 1 = k + 3 by ring] at h
  have hP : 0 < (k + 2) ^ k := by positivity
  have e1 : (k + 2) ^ (k + 1) = (k + 2) * (k + 2) ^ k := by ring
  have e2 : (k + 2) ^ (k + 2) = (k + 2) * (k + 2) * (k + 2) ^ k := by ring
  have e3 : (k + 3) ^ (k + 2) = (k + 3) * (k + 3) ^ (k + 1) := by ring
  rw [e1] at h
  rw [e2, e3]
  nlinarith

/-- **In the naive shuffle of $n \ge 1$ cards, where each of $n$ steps swaps position $t$ with a
position drawn uniformly from all $n$, the draws independent, the card that starts at position $0$
ends at each position with probability $1/n$.** For $n \ge 1$, cards $c$ and positions $j$ with
$c = 0$, under the uniform law on the $n^n$ draw sequences (independent uniform draws), the
probability that position $j$ holds card $c$ after the shuffle is $1/n$.

Source: derived here. -/
theorem first_card_uniform {n : ℕ} [NeZero n] (c j : Fin n) (hc : (c : ℕ) = 0) :
    ((uniformFintype (Fin n → Fin n)).toOuterMeasure {d | naiveShuffle d j = c}).toReal =
      1 / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  rw [prob_count, count_first c hc m le_rfl j]
  push_cast
  rw [pow_succ]
  field_simp

/-- **In the naive shuffle of $n \ge 1$ cards, where each of $n$ steps swaps position $t$ with a
position drawn uniformly from all $n$, the draws independent, the card that starts last ends at
position $j < n - 1$ with probability
$\frac{1}{n}\left(\left(\frac{n-1}{n}\right)^{n-1-j} + \left(\frac{n-1}{n}\right)^{n-1}\right)$ and
at position $n - 1$ with probability $1/n$.** For $n \ge 1$ and the card $c = n - 1$, under the
uniform law on the $n^n$ draw sequences (independent uniform draws):

1. for every position $j < n - 1$, the probability that position $j$ holds card $c$ after the
   shuffle is
   $\frac{1}{n}\left(\left(\frac{n-1}{n}\right)^{n-1-j} + \left(\frac{n-1}{n}\right)^{n-1}\right)$;
2. the probability that position $n - 1$ holds card $c$ after the shuffle is $1/n$.

Source: derived here; that this shuffle is biased is in substance in D. P. Robbins and E. D. Bolker,
*The bias of three pseudo-random shuffles*, Aequationes Mathematicae 22 (1981). -/
theorem last_card {n : ℕ} [NeZero n] (c : Fin n) (hc : (c : ℕ) = n - 1) :
    (∀ j : Fin n, (j : ℕ) < n - 1 →
      ((uniformFintype (Fin n → Fin n)).toOuterMeasure {d | naiveShuffle d j = c}).toReal =
        1 / n * (((n - 1 : ℝ) / n) ^ (n - 1 - (j : ℕ)) + ((n - 1 : ℝ) / n) ^ (n - 1))) ∧
    ((uniformFintype (Fin n → Fin n)).toOuterMeasure {d | naiveShuffle d c = c}).toReal =
      1 / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  have hcm : c = ⟨m, by omega⟩ := Fin.ext hc
  have hstep := fun j => count_step m le_rfl c j
  have hlast := fun j => count_last c (by simpa using hc) m (by simp) j
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [prob_count, hstep j, ite_eq_right (fun e => by rw [e] at hj; simp at hj), hlast, hlast]
    simp only [lt_irrefl, ite_false, ← hcm, ite_true, hj, Nat.add_sub_cancel]
    push_cast
    have e : (m + 1 : ℝ) ^ (m + 1) = (m + 1) * (m + 1) ^ (m - (j : ℕ)) * (m + 1) ^ (j : ℕ) := by
      rw [mul_assoc, ← pow_add, show m - (j : ℕ) + j = m by omega, pow_succ, mul_comm]
    rw [e, div_pow, div_pow]
    have h0 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ^ (m - (j : ℕ)) = (m : ℝ) ^ (m - (j : ℕ) - 1) * m := by
      rw [← pow_succ, show m - (j : ℕ) - 1 + 1 = m - (j : ℕ) by omega]
    field_simp
    rw [show (m + 1 : ℝ) ^ m = (m + 1) ^ (m - (j : ℕ)) * (m + 1) ^ (j : ℕ) by
      rw [← pow_add, show m - (j : ℕ) + j = m by omega]]
    rw [show m - 1 - (j : ℕ) = m - (j : ℕ) - 1 by omega]
    rw [add_sub_cancel_right, hm']
    ring
  · rw [prob_count, hstep c, ite_eq_left hcm]
    push_cast
    rw [pow_succ]
    field_simp

/-- **For $n \ge 3$ cards, the deck after the naive shuffle, in which each of $n$ steps swaps
position $t$ with a position drawn uniformly from all $n$, the draws independent, is not uniformly
distributed on the $n!$ orders.** For $n \ge 3$, the law of the deck after the shuffle under the
uniform law on the $n^n$ draw sequences (independent uniform draws) is not the uniform law on the
permutations of the $n$ positions.

Source: in substance, D. P. Robbins and E. D. Bolker, *The bias of three pseudo-random shuffles*,
Aequationes Mathematicae 22 (1981); derived here: this statement, through the two positions of the
card that starts last. -/
theorem not_uniform {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (uniformFintype (Fin n → Fin n)).map naiveShuffle ≠ uniformFintype (Equiv.Perm (Fin n)) := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  set c : Fin (k + 3) := ⟨k + 2, by omega⟩ with hc
  set z : Fin (k + 3) := ⟨0, by omega⟩ with hz
  -- Under the uniform law on orders, card `c` is as likely at position `0` as at position `c`.
  have hsym : Fintype.card {σ : Equiv.Perm (Fin (k + 3)) | σ z = c} =
      Fintype.card {σ : Equiv.Perm (Fin (k + 3)) | σ c = c} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight (Equiv.swap z c)) fun σ => by
      simp only [Set.mem_ofPred_eq, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right])
  have hu : (uniformFintype (Equiv.Perm (Fin (k + 3)))).toOuterMeasure {σ | σ z = c} =
      (uniformFintype (Equiv.Perm (Fin (k + 3)))).toOuterMeasure {σ | σ c = c} := by
    simp only [toOuterMeasure_uniformFintype_apply, hsym]
  have hprob : ∀ a : Fin (k + 3),
      (uniformFintype (Fin (k + 3) → Fin (k + 3))).toOuterMeasure {d | naiveShuffle d a = c} =
      (uniformFintype (Equiv.Perm (Fin (k + 3)))).toOuterMeasure {σ | σ a = c} := by
    intro a
    rw [← h, toOuterMeasure_map_apply]
    rfl
  have heq : ((uniformFintype (Fin (k + 3) → Fin (k + 3))).toOuterMeasure
        {d | naiveShuffle d z = c}).toReal =
      ((uniformFintype (Fin (k + 3) → Fin (k + 3))).toOuterMeasure
        {d | naiveShuffle d c = c}).toReal := by
    rw [hprob z, hprob c, hu]
  obtain ⟨hlt, hlast⟩ := last_card c (by simp [hc])
  rw [hlt z (by simp [hz]), hlast] at heq
  simp only [hz, Nat.sub_zero, show k + 3 - 1 = k + 2 by omega] at heq
  have h0 : (k + 3 : ℝ) ≠ 0 := by positivity
  push_cast at heq
  rw [show (k + 3 - 1 : ℝ) = k + 2 by ring] at heq
  field_simp at heq
  have := two_mul_pow_lt k
  have h3 : (2 * (k + 2) ^ (k + 2) : ℝ) < (k + 3) ^ (k + 2) := by exact_mod_cast this
  rw [div_pow] at heq
  have hpos : (0 : ℝ) < (k + 3) ^ (k + 2) := by positivity
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hpos.ne'] at heq
  linarith

end Cslib.Algorithms.Lean.NaiveShuffle
