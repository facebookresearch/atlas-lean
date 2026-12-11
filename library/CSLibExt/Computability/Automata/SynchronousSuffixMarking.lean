/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Synchronous propagation of state distinctions -/

@[expose] public section
namespace SuffixMarks

/-- **Compute the state pairs marked after a prescribed number of synchronous passes.**
The initial marks compare the outputs without reading a letter. Each later pass tests
all successors against the *previous* table and keeps the initial output test. The list
of input symbols need not be duplicate free, but must cover the alphabet for completeness.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
DFA minimization and MinDFATable, pp. 18–19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a
synchronous variant of the lecture's distinguishability table. -/
def mark {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (alphabet : List A) :
    Nat → Q → Q → Bool
  | 0,p,q => decide (p ∈ M.accept) != decide (q ∈ M.accept)
  | n+1,p,q => (decide (p ∈ M.accept) != decide (q ∈ M.accept)) ||
      alphabet.any (fun a => mark M alphabet n (M.step p a) (M.step q a))

/-- **A marked pair has exactly the bounded distinguishing-suffix interpretation.**
At depth $n$ a mark means some word of length at most $n$ ends in states with different
outputs. If two consecutive full tables coincide, their marks already describe all
finite distinguishing suffixes. No bound on the number of passes to stabilization or
comparison count for an in-place implementation is claimed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
DFA minimization and MinDFATable, pp. 18–19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the marking algorithm and its stopping criterion. Exact word lengths per pass below refer to
simultaneous reads of the previous table. -/
theorem bounded {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (alph : List A)
    (covers : ∀ a, a ∈ alph) (n : Nat) :
    (∀ p q, mark M alph n p q=true ↔ ∃ w : List A, w.length ≤ n ∧
      decide (M.evalFrom p w ∈ M.accept) ≠ decide (M.evalFrom q w ∈ M.accept)) ∧
    (mark M alph n=mark M alph (n+1) → ∀ p q, mark M alph n p q=true ↔
      ∃ w : List A, decide (M.evalFrom p w ∈ M.accept) ≠ decide (M.evalFrom q w ∈ M.accept)) := by
  have spec (k p q) : mark M alph k p q=true ↔ ∃ w : List A, w.length ≤ k ∧
      decide (M.evalFrom p w ∈ M.accept) ≠ decide (M.evalFrom q w ∈ M.accept) := by
    induction k generalizing p q with
    | zero => simp [mark]
    | succ k ih =>
      simp only [mark,Bool.or_eq_true,List.any_eq_true,bne_iff_ne]
      constructor
      · rintro (h|⟨a,_,h⟩)
        · exact ⟨[],by simp,h⟩
        · obtain ⟨w,le,diff⟩ := (ih ..).1 h; exact ⟨a::w,by simp [le],diff⟩
      · rintro ⟨w,le,diff⟩; cases w with
        | nil => exact Or.inl diff
        | cons a w => exact Or.inr ⟨a,covers a,(ih ..).2 ⟨w,by simpa using le,diff⟩⟩
  refine ⟨spec n,?_⟩; intro fixed p q
  constructor
  · intro h; obtain ⟨w,_,d⟩ := (spec ..).1 h; exact ⟨w,d⟩
  · rintro ⟨w,d⟩
    induction w generalizing p q with
    | nil => exact (spec ..).2 ⟨[],by simp,d⟩
    | cons a w ih =>
      rw [fixed]; simp only [mark,Bool.or_eq_true,List.any_eq_true]
      exact Or.inr ⟨a,covers a,ih (M.step p a) (M.step q a) d⟩

end SuffixMarks
