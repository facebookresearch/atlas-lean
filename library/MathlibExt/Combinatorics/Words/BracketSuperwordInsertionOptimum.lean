/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Shortest balanced superwords in the one-type bracket language -/

@[expose] public section
namespace BracketPatch

/-- **Count the unmatched closing and opening brackets after cancelling matched pairs.**
False is an opening bracket. Prepending an opening bracket cancels one pending close if
available; otherwise it remains pending itself. A prepended close remains unmatched.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced-parenthesis grammars, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is an
unmatched-bracket summary for the one-type parenthesis language. -/
def debt : List Bool → Nat × Nat
  | [] => (0,0)
  | true::s => let (c,o) := debt s; (c+1,o)
  | false::s => let (c,o) := debt s; (c-1,if c=0 then o+1 else o)

/-- **Read left to right, rejecting a close at depth zero and returning final depth otherwise.**
Starting at zero and returning zero is the balanced-language criterion. Intermediate
underflow is not repaired by an opening bracket later in the word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced-parenthesis grammars, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The stack depth
realizes ordinary one-type bracket matching. -/
def read (h : Nat) : List Bool → Option Nat
  | [] => some h | false::s => read (h+1) s | true::s => if h=0 then none else read (h-1) s

/-- **Prepending the missing opens and appending the missing closes is globally optimal.**
The constructed superword is balanced. In every balanced superword, even with arbitrary
interior insertions, the number of added opens is at least the unmatched closing count
and the number of added closes is at least the unmatched opening count. These bounds are
attained simultaneously, so their sum is the exact insertion distance.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
balanced-parenthesis grammars, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for balanced
parenthesis strings and their characterization by equal counts with no prefix having more closing
than opening brackets. The two lower bounds on inserted brackets, the balanced completion and its
optimality are derived here. -/
theorem shortest (w : List Bool) :
    let (c,o) := debt w
    let fix := List.replicate c false++w++List.replicate o true
    w.Sublist fix ∧ read 0 fix=some 0 ∧ fix.length=w.length+c+o ∧
      ∀ v, w.Sublist v → read 0 v=some 0 →
        w.count false+c≤v.count false ∧ w.count true+o≤v.count true ∧ fix.length≤v.length := by
  have spec (s : List Bool) (h : Nat) : read h s=
      if (debt s).1≤h then some (h-(debt s).1+(debt s).2) else none := by
    induction s generalizing h with
    | nil => simp [debt,read]
    | cons b s ih => rcases e : debt s with ⟨c,o⟩; cases b <;> simp [debt,read,ih,e]; all_goals
                       split_ifs <;> simp_all <;> omega
  have balance (s : List Bool) : (debt s).2+s.count true=(debt s).1+s.count false := by
    induction s with
    | nil => rfl
    | cons b s ih => rcases e : debt s with ⟨c,o⟩; simp only [e] at ih
                     cases b <;> by_cases z : c=0 <;> simp [debt,e,z] <;> omega
  have bound {s t : List Bool} (sub : s.Sublist t) :
      s.count false+(debt s).1≤t.count false+(debt t).1 := by
    induction sub with
    | slnil => rfl
    | cons b h ih => cases b <;> simp [debt] <;> omega
    | cons_cons b h ih => have cnt := h.count_le false; cases b <;> simp [debt] <;> omega
  have cat (a b : List Bool) (h : Nat) : read h (a++b)=(read h a).bind (fun k => read k b) := by
    induction a generalizing h with
    | nil => rfl
    | cons c a ih => cases c <;> simp [read,ih]; split <;> simp
  have opens (n h : Nat) : read h (List.replicate n false)=some (h+n) := by
    induction n generalizing h with
    | zero => simp [read]
    | succ n ih => simp [List.replicate_succ,read,ih]; omega
  have closes (n : Nat) : read n (List.replicate n true)=some 0 := by
    induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,read] using ih
  rcases e : debt w with ⟨c,o⟩; dsimp only
  refine ⟨?_,?_,by simp; omega,?_⟩
  · exact (List.sublist_append_right _ w).trans (List.sublist_append_left ..)
  · simp [cat,opens,spec w c,e,closes]
  · intro v sub balanced; have dv := spec v 0; rcases f : debt v with ⟨a,b⟩; simp [f,balanced] at dv
    have lo := bound sub; have balv := balance v; have balw := balance w
    have sz (s : List Bool) : s.count false+s.count true=s.length := by
      induction s with | nil => rfl | cons p s ih => cases p <;> simp_all <;> omega
    have := sz w; have := sz v; rw [e,f] at lo; rw [e] at balw; rw [f] at balv
    simp at *; omega

end BracketPatch
