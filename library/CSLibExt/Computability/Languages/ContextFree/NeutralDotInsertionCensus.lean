/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Tactic

/-! # Decorating a parenthesis skeleton with a bounded supply of neutral dots -/

@[expose] public section
namespace DotCensus

/-- **Generate decorations of a skeleton with exactly the specified number of dots.**
A dot is none and a parenthesis is its original step wrapped in some. At a nonempty
skeleton and positive budget, one may emit the next parenthesis or consume a dot. The
outputs of these two branches have distinct first symbols, even for repeated parentheses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
Exercise 1(v), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This enumerates
decorations of one fixed projection for the grammar exercise. -/
def decorate : List DyckStep → Nat → List (List (Option DyckStep))
  | [],k => [List.replicate k none]
  | a::u,0 => [(a::u).map some]
  | a::u,k+1 => (decorate u (k+1)).map (some a::·) ++ (decorate (a::u) k).map (none::·)
termination_by u k => u.length+k

private theorem pureDots (w : List (Option DyckStep)) :
    w.filterMap id=[] → w=List.replicate (w.count none) none := by
  induction w with
  | nil => simp
  | cons a w ih => cases a with
    | none => intro h; have e := ih (by simpa using h)
              simpa [List.replicate_succ] using congrArg (none::·) e
    | some a => simp

private theorem clean (w : List (Option DyckStep)) :
    w.count none=0 → w=(w.filterMap id).map some := by
  induction w with
  | nil => simp
  | cons a w ih => cases a with
    | none => simp
    | some a => intro h; have e := ih (by simpa using h)
                simpa using congrArg (some a::·) e

private theorem exactList (u : List DyckStep) (k : Nat) :
    (∀ w, w ∈ decorate u k ↔ w.filterMap id=u ∧ w.count none=k) ∧
    (decorate u k).Nodup ∧ (decorate u k).length=(u.length+k).choose k := by
  induction u generalizing k with
  | nil =>
    refine ⟨?_,by simp [decorate],by simp [decorate]⟩
    intro w; simp only [decorate,List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h,e⟩; rw [←e]; exact pureDots _ h
  | cons a u iu => induction k with
    | zero =>
      refine ⟨?_,by simp [decorate],by simp [decorate]⟩
      intro w; simp only [decorate,List.mem_singleton]
      constructor
      · rintro rfl; constructor
        · simp
        · exact List.count_eq_zero.mpr (by simp)
      · rintro ⟨h,z⟩; exact (clean w z).trans (congrArg (List.map some) h)
    | succ k ik =>
      obtain ⟨mu,nu,lu⟩ := iu (k+1); obtain ⟨mk,nk,lk⟩ := ik
      refine ⟨?_,?_,?_⟩
      · intro w; cases w with
        | nil => simp [decorate]
        | cons b w =>
          cases b with
          | none => simp [decorate,mu,mk,and_comm]
          | some b => by_cases e : a=b <;>
              simp [decorate,mu,mk,e,eq_comm (a:=b) (b:=a),and_comm]
      · rw [decorate,List.nodup_append]
        refine ⟨nu.map (fun _ _ e => (List.cons.inj e).2),
          nk.map (fun _ _ e => (List.cons.inj e).2),?_⟩
        intro t ht j hj; obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hj; simp
      · simp only [decorate,List.length_append,List.length_map,lu,lk,List.length_cons]
        rw [Nat.succ_add, Nat.succ_add]
        exact ((Nat.add_comm ..).trans (Nat.choose_succ_succ _ _).symm)

/-- **Erasing the dots fixes the skeleton and yields an exact binomial census.**
For a fixed balanced parenthesis word of length $n$, the list at budget $k$ contains
exactly the words projecting to it with $k$ dots, without duplicates. Its length is
$\binom{n+k}{k}$. Concatenating the five budget layers through four therefore has the
sum of their five binomial counts; layers with different budgets cannot overlap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
Exercise 1(v), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source asks for
the bounded-dot language. These per-skeleton enumeration and counting formulas refine that
specification, not the number of derivations of a grammar. -/
theorem count (d : DyckWord) (k : Nat) :
    (∀ w, w ∈ decorate d.toList k ↔ w.filterMap id=d.toList ∧ w.count none=k) ∧
    (decorate d.toList k).Nodup ∧ (decorate d.toList k).length=(d.toList.length+k).choose k ∧
    ((List.range 5).flatMap (decorate d.toList)).length=
      ((List.range 5).map (fun j => (d.toList.length+j).choose j)).sum := by
  obtain ⟨m,n,l⟩ := exactList d.toList k
  refine ⟨m,n,l,?_⟩; simp [List.length_flatMap,fun j => (exactList d.toList j).2.2]

end DotCensus
