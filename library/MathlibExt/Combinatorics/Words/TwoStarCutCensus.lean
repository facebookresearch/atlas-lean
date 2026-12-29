/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Cut multiplicities for the binary expression $(1^*0)^*(0^*1)^*$ -/

@[expose] public section
namespace StarCuts

/-- **Decode the run sizes in a starred block expression.**
For delimiter $b$, each block is a run of the opposite letter followed by one $b$.
The empty size list represents the empty word, while a zero size represents a lone delimiter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(e), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the two
starred factors of the expression in the exercise. -/
def draw (b : Bool) (sizes : List Nat) : List Bool :=
  sizes.flatMap fun k => List.replicate k (!b) ++ [b]

/-- **List all cuts of a word as ordered pairs of segments.**
Prepending a letter extends the left segment of each old cut and introduces one further
cut before the whole word. Even equal-valued letters occupy distinct positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(e), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This list counts
the different boundaries between the exercise's two factors. -/
def splits : List Bool → List (List Bool × List Bool)
  | [] => [([],[])]
  | b::w => ([],b::w)::(splits w).map (fun (x,y) => (b::x,y))

private theorem snoc (w : List Bool) (b : Bool) : splits (w++[b]) =
    (splits w).map (fun (x,y) => (x,y++[b])) ++ [(w++[b],[])] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [splits,ih,List.map_map,Function.comp_def]

private def valid (b : Bool) (w : List Bool) : Bool := w.getLast?.elim true (· == b)
private theorem lastBit (u : List Bool) (a b : Bool) : valid b (u++[a]) = (a==b) := by
  simp [valid]

/-- **All cuts have a last-letter test and their exact number depends on the final bit.**
A cut is legal precisely when its first segment is generated with zero delimiter and its
second with one delimiter. Each segment may be empty. There is one legal cut of an empty
word or a word ending in zero. For a word ending in one the count is one plus the number
of zeros preceding the last bit. Here `false` stands for the digit 0 and `true` for 1.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(e), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source asks for
language equality. The boundary test and exact number of valid split positions are proved here
rather than attributed to the exercise. -/
theorem census (w : List Bool) :
    (∀ b x, x.getLast?.elim true (· == b)=true ↔ ∃ ks, draw b ks=x) ∧
    ((splits w).filter (fun (x,y) => x.getLast?.elim true (· == false) &&
      y.getLast?.elim true (· == true))).length =
      if w.getLast?=some true then w.count false+1 else 1 := by
  have runs (b : Bool) (s : List Bool) : ∃ ks k, s=draw b ks++List.replicate k (!b) := by
    induction s using List.reverseRecOn with
    | nil => exact ⟨[],0,rfl⟩
    | append_singleton s a ih =>
      obtain ⟨ks,k,rfl⟩ := ih; by_cases e : a=b
      · subst a; exact ⟨ks++[k],0,by simp [draw,List.append_assoc]⟩
      · have h : a = !b := by cases a <;> cases b <;> simp_all
        exact ⟨ks,k+1,by simp [List.replicate_succ',h,List.append_assoc]⟩
  have gen (b : Bool) (s : List Bool) : valid b s=true ↔ ∃ ks, draw b ks=s := by
    constructor
    · cases s using List.reverseRecOn with
      | nil => exact fun _ => ⟨[],rfl⟩
      | append_singleton u a =>
        rw [lastBit]; intro e; obtain ⟨ks,k,rfl⟩ := runs b u
        exact ⟨ks++[k],by simpa [draw,List.append_assoc] using of_decide_eq_true e |>.symm⟩
    · rintro ⟨ks,rfl⟩; cases ks using List.reverseRecOn with
      | nil => rfl
      | append_singleton ks k => simp [draw,valid]
  have left (s : List Bool) :
      ((splits s).filter (fun p => valid false p.1)).length=s.count false+1 := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s a ih =>
      cases a <;> simp [snoc,List.filter_map,Function.comp_def,lastBit] at * <;> omega
  refine ⟨gen,?_⟩
  change ((splits w).filter (fun p => valid false p.1 && valid true p.2)).length=_
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a =>
    cases a <;> simp [snoc,List.filter_map,Function.comp_def,valid]
    simpa [valid] using left w

end StarCuts
