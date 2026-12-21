/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AdjacentSwaps
import Mathlib.Tactic

/-! # Pair swapping and the parity of a word's length -/

@[expose] public section
namespace SwapRev

private theorem suffix {A : Type*} (u v : List A) (e : u.length % 2 = 0) :
    (u++v).swapPairs=u.swapPairs++v.swapPairs := by
  induction u using List.swapPairs.induct with
  | case1 => rfl
  | case2 a => simp at e
  | case3 a b s ih =>
    simp only [List.length_cons] at e; simp [List.swapPairs,ih (by omega)]

private theorem evenRev {A : Type*} (s : List A) (e : s.length % 2 = 0) :
    s.reverse.swapPairs=s.swapPairs.reverse := by
  induction s using List.swapPairs.induct with
  | case1 => rfl
  | case2 a => simp at e
  | case3 a b s ih =>
    have even : s.length % 2 = 0 := by simp at e; omega
    have form : (a::b::s).reverse=s.reverse++[b,a] := by simp [List.append_assoc]
    rw [form,suffix _ _ (by simpa using even),ih even]; simp [List.swapPairs,List.append_assoc]

private theorem shifted {A : Type*} (a : A) (s : List A) :
    (a::s).swapPairs=a::s.swapPairs ↔ ∀ x ∈ s, x=a := by
  induction s generalizing a with
  | nil => simp [List.swapPairs]
  | cons b s ih =>
    change b::a::s.swapPairs = a::(b::s).swapPairs ↔ _
    rw [List.cons.injEq,List.forall_mem_cons]; constructor
    · rintro ⟨rfl,e⟩; exact ⟨rfl,(ih _).mp e.symm⟩
    · rintro ⟨rfl,h⟩; exact ⟨rfl,((ih _).mpr h).symm⟩

/-- **Pair swapping commutes with reversal exactly on even words and constant odd words.**
If the length is even, reading from the opposite end picks the same pairs in reverse order.
For odd length it picks the shifted pairing instead. The two pairings give equal output
only if adjacent constraints propagate a single value through the entire word. Empty and
one-symbol words are included, with no nonempty-alphabet hypothesis.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 10, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the even identity. The converse description at odd length is proved
here. -/
theorem classify {A : Type*} (w : List A) : w.reverse.swapPairs=w.swapPairs.reverse ↔
    w.length % 2 = 0 ∨ ∃ a, ∀ x ∈ w, x=a := by
  by_cases e : w.length % 2 = 0
  · exact iff_of_true (evenRev w e) (Or.inl e)
  cases w with
  | nil => simp at e
  | cons a s =>
    have even : s.length % 2 = 0 := by simp at e; omega
    have eq : (a::s).reverse.swapPairs = (a::s.swapPairs).reverse := by
      rw [List.reverse_cons,suffix _ _ (by simpa using even),evenRev s even]; simp [List.swapPairs]
    rw [eq,List.reverse_inj,eq_comm,shifted]; simp only [e,false_or,List.forall_mem_cons]
    constructor
    · intro h; exact ⟨a,rfl,h⟩
    · rintro ⟨_,rfl,h⟩; exact h

end SwapRev
