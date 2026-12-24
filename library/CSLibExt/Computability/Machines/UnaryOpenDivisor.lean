/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Testing divisibility inside an open interval in unary -/

@[expose] public section
namespace UnaryDivisor

/-- **Cycle once for each input tally.**
The current remainder increments unless that increment reaches the candidate divisor, in
which case it resets to zero. `residue_eq_mod` gives its value from a remainder below the
divisor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This tally scan supplies a
division-free inner test for the exercise. -/
def residue (d : Nat) : Nat → List Unit → Nat
  | r,[] => r
  | r,_::w => residue d (if r+1=d then 0 else r+1) w

/-- **The tally scan computes a remainder.** Starting from a remainder $r<d$, scanning the
word $w$ gives $(r+|w|) \bmod d$. -/
theorem residue_eq_mod (d r : Nat) (w : List Unit) (hr : r < d) :
    residue d r w = (r+w.length)%d := by
  induction w generalizing r with
  | nil => simpa [residue] using (Nat.mod_eq_of_lt hr).symm
  | cons a w ih =>
    rw [residue]; by_cases eq : r+1=d
    · rw [ite_eq_left eq,ih 0 (by omega)]; simp only [Nat.zero_add,List.length_cons]
      rw [show r+(w.length+1) = w.length+d by omega,Nat.add_mod_right]
    · rw [ite_eq_right eq,ih _ (by omega)]; simp only [List.length_cons]; congr 1; omega

private def candidates (lo hi : Nat) := (List.range hi).filter (fun d => decide (lo<d))

/-- **Try every positive interior candidate, returning a witness.**
The three numbers are unary words. Test candidates strictly above the lower length and
strictly below the upper length. Return the first exact divisor if present. A zero dividend
is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the decision part of
the unary interval-factoring exercise. -/
@[no_expose] def check (num lo hi : List Unit) : Option Nat :=
  (candidates lo.length hi.length).find? (fun d => residue d 0 num == 0)

/-- **Exact open-interval decision for unary divisors.**
The search succeeds precisely if a strictly interior divisor exists. Every witness returned
satisfies both inequalities and divides the dividend.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requests polynomial time
for unary encoding; the exact decision result is proved here, and no running time is
claimed. -/
theorem specification (num lo hi : List Unit) :
    ((check num lo hi).isSome = true ↔ ∃ d, lo.length < d ∧ d < hi.length ∧ d ∣ num.length) ∧
    (∀ d, check num lo hi = some d → lo.length < d ∧ d < hi.length ∧ d ∣ num.length) := by
  let ds := candidates lo.length hi.length
  have mem (d) : d ∈ ds ↔ lo.length < d ∧ d < hi.length := by simp [ds,candidates,and_comm]
  have divides (d) (hd : d ∈ ds) : (residue d 0 num == 0) = true ↔ d ∣ num.length := by
    rw [residue_eq_mod _ _ _ (by have := (mem d).1 hd; omega)]; simp [Nat.dvd_iff_mod_eq_zero]
  constructor
  · change (ds.find? _).isSome = true ↔ _; rw [List.find?_isSome]
    exact ⟨fun ⟨d,hd,h⟩ => ⟨d,(mem d).1 hd |>.1,(mem d).1 hd |>.2,(divides d hd).1 h⟩,
      fun ⟨d,l,u,p⟩ => ⟨d,(mem d).2 ⟨l,u⟩,(divides _ ((mem d).2 ⟨l,u⟩)).2 p⟩⟩
  · intro d e; change ds.find? (fun k => residue k 0 num == 0) = some d at e
    have hd := List.mem_of_find?_eq_some e
    have pos := List.find?_some (p := fun k => residue k 0 num == 0) e
    exact ⟨((mem d).1 hd).1,((mem d).1 hd).2,(divides d hd).1 pos⟩

end UnaryDivisor
