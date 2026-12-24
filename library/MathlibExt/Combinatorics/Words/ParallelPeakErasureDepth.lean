/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Parallel cancellation of adjacent bracket pairs -/

@[expose] public section
namespace PeakRounds

/-- **A balanced bracket forest is empty or has a first matched pair and a remaining forest.**
The first argument of a pair is its interior; the second is the suffix after its closing
bracket. All brackets have the same type.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Defined here. -/
inductive Forest where
  | nil | pair (inside rest : Forest)
  deriving DecidableEq, Repr

/-- **Depth is the maximum number of pairs nested at a position of the forest.**
The empty forest has depth zero. Pairs in the suffix lie outside the first pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Defined here. -/
def depth : Forest → Nat
  | .nil => 0 | .pair l r => max (depth l+1) (depth r)

/-- **A simultaneous round may delete any subset of pairs whose interiors were empty.**
Retained pairs permit simultaneous rounds in their interiors and suffixes. A parent
exposed during a round is eligible only in a later round. Idle rounds are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Defined here. -/
inductive Round : Forest → Forest → Prop where
  | nil : Round .nil .nil
  | keep {l l' r r'} : Round l l' → Round r r' → Round (.pair l r) (.pair l' r')
  | erase {r r'} : Round r r' → Round (.pair .nil r) r'

/-- **The full round removes every initially adjacent matching pair.**
Nonempty interiors prevent their enclosing pair from disappearing on this round.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Defined here. -/
def peel : Forest → Forest
  | .nil => .nil
  | .pair l r => if l=.nil then peel r else .pair (peel l) (peel r)

/-- **A legal schedule of exactly the specified number of parallel rounds joins the forests.**
There is no charge for the number of disjoint pairs removed in one round.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Defined here. -/
def Runs : Nat → Forest → Forest → Prop
  | 0,t,u => t=u | n+1,t,u => ∃ s, Round t s ∧ Runs n s u

/-- **The nesting depth is exactly the least possible number of parallel rounds to empty.**
After any legal round depth drops by at most one, and the full round removes exactly one
level unless the forest was empty. A round budget reaches empty precisely when it covers
the initial depth; under the full-round schedule the empty forest stays empty thereafter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 27, p. 16; Lecture 5, balanced-parenthesis grammars, p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
balanced parentheses and adjacent-pair erasure. Proved here. -/
theorem minimum (t : Forest) (n : Nat) :
    Round t (peel t) ∧ depth (peel t)=depth t-1 ∧
    (Runs n t .nil ↔ depth t≤n) ∧ (peel^[n] t=.nil ↔ depth t≤n) := by
  have zero (s : Forest) : depth s=0 ↔ s=.nil := by cases s <;> simp [depth]
  have full (s : Forest) : Round s (peel s) ∧ depth (peel s)=depth s-1 := by
    induction s with
    | nil => exact ⟨.nil,rfl⟩
    | pair l r il ir => by_cases e : l=.nil
                        · subst l; simp only [peel,ite_true,depth]; exact ⟨.erase ir.1,by omega⟩
                        · have pos : 0<depth l := by by_contra! h; exact e ((zero l).1 (by omega))
                          simp only [peel,ite_eq_right e,depth]
                          exact ⟨.keep il.1 ir.1,by have := il.2; have := ir.2; omega⟩
  have dec {s u : Forest} (h : Round s u) : depth s≤depth u+1 := by
    induction h <;> simp_all [depth]; omega
  have bound {s u : Forest} (k : Nat) (h : Runs k s u) : depth s≤depth u+k := by
    induction k generalizing s with
    | zero => exact h ▸ (by omega)
    | succ k ih => obtain ⟨v,e,f⟩ := h; have := dec e; have := ih f; omega
  have greedy (s : Forest) (k : Nat) : Runs k s (peel^[k] s) ∧ depth (peel^[k] s)=depth s-k := by
    induction k generalizing s with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => rw [Function.iterate_succ_apply]; obtain ⟨r,e⟩ := ih (peel s)
                   exact ⟨⟨_,(full s).1,r⟩,by rw [e,(full s).2]; omega⟩
  obtain ⟨r,e⟩ := greedy t n
  have reaches : peel^[n] t=.nil ↔ depth t≤n := by rw [←zero,e,Nat.sub_eq_zero_iff_le]
  exact ⟨(full t).1,(full t).2,⟨fun h => by simpa [depth] using bound n h,fun h => reaches.2 h ▸ r⟩,
    reaches⟩

end PeakRounds
