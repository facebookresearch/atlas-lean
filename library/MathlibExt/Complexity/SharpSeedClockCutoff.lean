/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Tight clock truncation on equally likely seeds -/

@[expose] public section
namespace SeedClock

/-- **Return a fixed fallback answer when the time allowance is exceeded.**
A run completing exactly at the deadline keeps its answer. Each argument describes a run
on one seed of a finite random experiment. There is no independence assumption on the
uncut answer and the duration of its run.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, p. 124 and Appendix A, Lemma A.10, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the truncation
convention in the expected-time comparison. -/
def cut {S : Type*} (clock : S → Nat) (answer : S → Bool) (t : Nat) (fallback : Bool) (s : S) :=
  if clock s ≤ t then answer s else fallback

/-- **The exact largest number of changed answers under a finite total work budget.**
With $N$ equiprobable seeds and total integer runtime at most $W$, each changed answer
costs at least $t+1$ units of work. The sharp count is therefore the smaller of $N$ and
$\lfloor W/(t+1)\rfloor$. For any inputs to this bound an extremal clock charges precisely
that many seeds $t+1$, gives the rest zero time, and flips every late answer to the fallback.
Zero-duration runs are permitted in this finite model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, p. 124 and Appendix A, Lemma A.10, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source applies Markov's inequality.
This proves the discrete optimum and attainment for a fixed fallback bit, not a bound on the
time for running a clock counter. -/
theorem sharp (N W t : Nat) (b : Bool) :
    let changed := fun (c : Fin N → Nat) (a : Fin N → Bool) =>
      (Finset.univ.filter fun s => cut c a t b s ≠ a s).card
    (∀ c a, (∑ s, c s) ≤ W → changed c a ≤ min N (W/(t+1))) ∧
    ∃ c a, (∑ s, c s) ≤ W ∧ changed c a = min N (W/(t+1)) := by
  intro changed
  constructor
  · intro c a budget
    let bad := Finset.univ.filter fun s => cut c a t b s ≠ a s
    change bad.card ≤ _
    refine le_min (by simpa using Finset.card_le_univ bad) ((Nat.le_div_iff_mul_le (by omega)).2 ?_)
    calc bad.card*(t+1) = ∑ _ ∈ bad, (t+1) := by simp
         _ ≤ ∑ i ∈ bad, c i := Finset.sum_le_sum fun i h => by
           have ne := (Finset.mem_filter.mp h).2; by_contra! fast
           exact ne (ite_eq_left (by omega : c i ≤ t))
         _ ≤ ∑ i, c i := Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
         _ ≤ W := budget
  · let k := min N (W/(t+1))
    let s : Finset (Fin N) := Finset.univ.filter (fun i => i.val<k)
    have card : s.card=k := by
      let e : s ≃ Fin k := {
        toFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
        invFun := fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt (min_le_left ..)⟩,by simp [s]⟩
        left_inv := by intro i; rfl
        right_inv := by intro i; rfl }
      simpa using Fintype.card_congr e
    let c : Fin N → Nat := fun i => if i ∈ s then t+1 else 0
    refine ⟨c,fun _ => !b,?_,?_⟩
    · have h : k*(t+1) ≤ W := (Nat.le_div_iff_mul_le (by omega)).mp (min_le_right ..)
      simpa [c,Finset.sum_ite_mem,card] using h
    · have eq : (Finset.univ.filter (fun i : Fin N => cut c (fun _ => !b) t b i ≠ !b)) = s := by
        ext i; by_cases h : i ∈ s <;> simp [cut,c,h]
      exact (congrArg Finset.card eq).trans card

end SeedClock
