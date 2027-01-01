/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Fair bounded simulations with repeated printer output -/

@[expose] public section
namespace TriangularPrinter

/-- **Accept within a bounded simulation.**
The step map updates a configuration and the predicate reports acceptance. Check the initial
configuration before spending fuel; a previously observed acceptance stays observed even
if the machine's next transition would leave that configuration.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, Theorem 5.5.2, pp. 178–180,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This gives a
finite-budget implementation of the recognizer test in the inner loop. -/
def hit {S : Type*} (step : S → S) (accept : S → Bool) : Nat → S → Bool
  | 0,s => accept s
  | n+1,s => accept s || hit step accept n (step s)

private theorem mono {S} (f : S → S) (a : S → Bool) (n m : Nat) (h : n ≤ m) (s : S)
    (ok : hit f a n s = true) : hit f a m s = true := by
  induction n generalizing m s with
  | zero => cases m <;> simp_all [hit]
  | succ n ih => cases m with
    | zero => omega
    | succ m => simp only [hit,Bool.or_eq_true] at ok ⊢; exact ok.imp_right (ih m (by omega) (f s))

/-- **Indices sent to the printer in one round.**
The input listing is indexed from zero, so round $n$ considers indices strictly below $n$.
Each of these independent simulations starts fresh with $n$ ticks. Round $n$ returns, in
increasing order, exactly those indices $i<n$ whose run from `start i` visits an accepting
configuration at some time from $0$ through $n$ inclusive. The empty round emits nothing.
Mapping the returned indices through an injective listing gives the printed words.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, Theorem 5.5.2, pp. 178–180,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This implements the
nested loops in the enumerator proof with zero-based indices. -/
def batch {S : Type*} (f : S → S) (a : S → Bool) (start : Nat → S) (n : Nat) : List Nat :=
  (List.range n).filter fun i => hit f a n (start i)

/-- **Exact first printing round and cumulative number of copies.**
Suppose the recognizer on index $i$ first accepts with budget $t$: it succeeds then and
fails at every smaller budget. Then the index occurs in round $n$ iff $n\ge\max(i+1,t)$,
and through round $N$ inclusive it is printed exactly $N+1-\max(i+1,t)$ times (truncated
subtraction). The index is absent from every round iff no finite budget accepts it. This
counts output by index; equal words at two indices would contribute both counts unless the
listing is injective.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.5, Theorem 5.5.2, pp. 178–180,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives the
max bound for inclusion. Exact timing and duplicate counts are verified here. -/
theorem schedule {S : Type*} (f : S → S) (a : S → Bool) (start : Nat → S) (i : Nat) :
    (∀ t, hit f a t (start i) = true → (∀ k < t, hit f a k (start i) = false) →
      (∀ n, i ∈ batch f a start n ↔ max (i+1) t ≤ n) ∧
      ∀ N, ((List.range (N+1)).flatMap (batch f a start)).count i = N+1-max (i+1) t) ∧
    ((∀ k, hit f a k (start i) = false) ↔ ∀ n, i ∉ batch f a start n) := by
  have mem (n) : i ∈ batch f a start n ↔ i < n ∧ hit f a n (start i) = true := by simp [batch]
  constructor
  · intro t ok early
    have first (n) : i ∈ batch f a start n ↔ max (i+1) t ≤ n := by
      rw [mem]; constructor
      · rintro ⟨le,h⟩; by_contra! hn; have := early n (by omega); simp_all
      · intro h; exact ⟨by omega,mono f a t n (by omega) _ ok⟩
    refine ⟨first,?_⟩; intro N
    have counts (n) : (batch f a start n).count i = if max (i+1) t ≤ n then 1 else 0 := by
      by_cases h : i ∈ batch f a start n
      · have nd : (batch f a start n).Nodup := List.nodup_range.filter _
        rw [ite_eq_left ((first n).1 h)]
        have low := List.count_pos_iff.mpr h
        have high := List.nodup_iff_count_le_one.mp nd i; omega
      · simp [mt (first n).2 h,List.count_eq_zero_of_not_mem h]
    have total (m : Nat) : ((List.range m).flatMap (batch f a start)).count i = m-max (i+1) t := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.count_append,ih,counts]
        split_ifs <;> omega
    exact total _
  · constructor
    · intro no n; simp [mem,no]
    · intro no k; cases e : hit f a k (start i) with
      | false => rfl
      | true => exact False.elim (no (max (i+1) k) ((mem _).2
          ⟨by omega,mono f a k _ (by omega) _ e⟩))

end TriangularPrinter
