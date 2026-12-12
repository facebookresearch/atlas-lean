/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

/-! # Pattern occurrences exposed by cutting a circular word -/

@[expose] public section
namespace CutPattern
open Finset

/-- **A circular start contributes one precisely when the full pattern agrees there.**
A start is a position, not a rotation class. Every pattern index is compared using
addition modulo the positive circumference.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
substrings and cyclic shifts. Defined here. -/
def hit {A : Type*} [DecidableEq A] {n k : Nat} [NeZero n] (text : Fin n → A)
    (pat : Fin k → A) (s : Fin n) := (decide (∀ j,text (s+(Fin.ofNat n j.val))=pat j)).toNat

/-- **For $1≤k≤n$, exposure counts matching starts that fit before the new end.** In that range
offset zero is the cut itself, and the last allowed offset is the circumference minus the pattern
length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes linear substrings. Defined here. -/
def exposed {A : Type*} [DecidableEq A] {n k : Nat} [NeZero n] (text : Fin n → A)
    (pat : Fin k → A) (c : Fin n) := ∑ j ∈ range (n-k+1),hit text pat (c+(Fin.ofNat n j))

/-- **Moving the cut from $c$ drops the start $c$ and adds the start $c+(n-k+1)$ modulo $n$.**
The added start coincides with the dropped start when $k=1$. On a circle of length $n>0$
and a pattern of length $1≤k≤n$, the sum of exposed counts over every cut is the circular
hit count times $n-k+1$. In particular equal linearized words arising from different cuts
still count separately. The full-length case has just one candidate start at each cut.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
cyclic shifts and substrings. Proved here. -/
theorem exposure {A : Type*} [DecidableEq A] {n k : Nat} [NeZero n] (text : Fin n → A)
    (pat : Fin k → A) (hk : 0 < k) (fits : k ≤ n) :
    let L := n-k+1
    (∀ c,exposed text pat c=((range L).filter (fun j => ∀ i : Fin k,
      text (c+(Fin.ofNat n (j+i.val)))=pat i)).card) ∧
    (∀ c,exposed text pat (c+1)+hit text pat c=
      exposed text pat c+hit text pat (c+(Fin.ofNat n L))) ∧
    (∑ c,exposed text pat c)=L*(∑ s,hit text pat s) ∧ (L≤n ∧ n<L+k) := by
  classical
  intro L
  let f := hit text pat
  have add (a b : Nat) : Fin.ofNat n (a+b)=Fin.ofNat n a+Fin.ofNat n b := by
    apply Fin.ext; simp [Fin.ofNat,Fin.add_def,Nat.add_mod]
  have roll (c : Fin n) (d : Nat) : (∑ j ∈ range d,f ((c+1)+(Fin.ofNat n j)))+f c=
      (∑ j ∈ range d,f (c+(Fin.ofNat n j)))+f (c+(Fin.ofNat n d)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,sum_range_succ,add d 1]
      have one : Fin.ofNat n 1=(1 : Fin n) := rfl
      rw [one,show c+1+Fin.ofNat n d=c+(Fin.ofNat n d+1) by abel]; omega
  refine ⟨?_,fun c => roll c L,?_,by dsimp [L]; omega⟩
  · intro c; unfold exposed hit; rw [card_filter]; apply sum_congr rfl; intro j _
    have e (i : Fin k) : c+Fin.ofNat n (j+i.val)=c+Fin.ofNat n j+Fin.ofNat n i.val := by
      rw [add,add_assoc]
    simp only [e]; split_ifs with h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h]; rfl
  · unfold exposed; rw [sum_comm]
    have per (j : Nat) : (∑ c : Fin n,f (c+Fin.ofNat n j))=∑ s,f s :=
      Equiv.sum_comp (Equiv.addRight (Fin.ofNat n j)) f
    change (∑ j ∈ range L,∑ c : Fin n,f (c+Fin.ofNat n j))=L*∑ s,f s
    rw [sum_congr rfl (fun j _ => per j)]; simp

end CutPattern
