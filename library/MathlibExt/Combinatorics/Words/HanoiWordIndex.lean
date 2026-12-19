/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Midpoint addressing in recursively doubled words -/

@[expose] public section
namespace HanoiWord

/-- **Recursive sandwich expansion.**
For an input with first symbol $a$, expand its tail once, then put $a$ between two copies
of that expansion. The empty source has empty output.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the recursion named hanoi in the exercise. -/
def expand {A : Type*} : List A → List A
  | [] => []
  | a :: w => let u := expand w; u ++ a :: u

/-- **Exact output size.**
For every source of length $n$, the expanded length plus one equals $2^n$. Thus no
subtraction convention is needed when the source is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the length identity; the proof uses the defining recursion. -/
theorem size {A : Type*} (w : List A) : (expand w).length + 1 = 2^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [expand,List.length_append,List.length_cons,Nat.pow_succ]; omega

/-- **Read a position without building the expanded word.**
Use zero-based addressing. Compare the index with the length of the left copy, computed
from the tail length. At its right boundary return the current symbol. In either copy
continue on the tail with the adjusted index. Reading an empty source returns no symbol.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This descent algorithm is supplied here for the exercise's expansion. -/
def readAt {A : Type*} : List A → Nat → Option A
  | [], _ => none
  | a :: w, i => let m := 2^w.length-1
                  if i < m then readAt w i else if i = m then some a else readAt w (i-m-1)

/-- **Midpoint lookup returns exactly the expanded word's indexed symbol.**
For every word and every natural index (also out-of-range ones), the recursive address
lookup agrees with direct indexing of the expanded word. Each call takes at most one
recursive branch on a shorter source; no unit-cost assumption about exponentiation is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lookup correctness is derived here; only the recursive word and its length are requested
by the source. -/
theorem lookup {A : Type*} (w : List A) (i : Nat) : readAt w i = (expand w)[i]? := by
  induction w generalizing i with
  | nil => simp [readAt,expand]
  | cons a w ih =>
    have sz := size w
    have eq : 2^w.length-1 = (expand w).length := by omega
    simp only [expand,readAt,eq]
    split
    · next h => rw [List.getElem?_append_left h,ih]
    · next h =>
      rw [List.getElem?_append_right (by omega)]
      split
      · next e => subst i; simp
      · next e =>
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i-(expand w).length ≠ 0 by omega)
        rw [hk]; exact ih k

end HanoiWord
