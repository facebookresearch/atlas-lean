/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.AdjacentInversion
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Recovering weak letter order from a rotation inversion ledger -/

@[expose] public section
namespace RotationOrder

/-- **The inversion count is the number of strictly decreasing pairs of positions.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed positions and word operations, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. The report uses the integer cast of `List.inversionCount`. -/
abbrev inv (w : List Nat) : Int := (w.inversionCount : Int)

/-- **The movie lists one inversion count per rotation and repeats the first at the end.**
The two lists are the part still to move and the part already moved, in cyclic order.
The second argument is the remaining part; the first argument starts empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed positions and word operations, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words. The rotation reports are local. Defined here. -/
def movie : List Nat → List Nat → List Int
  | p,[] => [inv p] | p,a::w => inv ((a::w)++p)::movie (p++[a]) w

/-- **Consecutive differences in the movie reverse the strict order of all letters present.**
Moving a leading occurrence removes its inversions with smaller letters and gains one
with each larger letter. Identical letters give the same change, while two distinct
letters have strictly ordered changes even in the presence of repeated intermediate
letters. Thus the differences recover every comparison at the original positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed positions and word operations, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. The rotation law and inverse comparisons are local. Proved here. -/
theorem decode (w : List Nat) :
    let diff := fun (xs : List Int) => List.zipWith (fun a b => b-a) xs xs.tail
    let delta := fun a => (w.countP (fun x => a<x) : Int)-(w.countP (fun x => x<a) : Int)
    diff (movie [] w)=w.map delta ∧
      ∀ a ∈ w,∀ b ∈ w,(a<b ↔ delta b<delta a) ∧ (a=b ↔ delta a=delta b) := by
  intro diff delta
  have last (s : List Nat) (a) : inv (s++[a])=inv s+s.countP (fun x => a<x) := by
    induction s with
    | nil => simp [inv, List.inversionCount]
    | cons x s ih =>
      by_cases q : a < x <;>
        simp [inv, List.inversionCount, List.countP_append, q] at ih ⊢ <;> omega
  let drift := fun (u : List Nat) a =>
    (u.countP (fun x => a<x) : Int)-(u.countP (fun x => x<a) : Int)
  have turn (a) (s : List Nat) : inv (s++[a])-inv (a::s)=drift (a::s) a := by
    rw [last]; simp [inv, List.inversionCount, drift]; ring
  have start p s : ∃ t,movie p s=inv (s++p)::t := by
    cases s with
    | nil => exact ⟨[],rfl⟩
    | cons a s => exact ⟨_,rfl⟩
  have loop' (s p : List Nat) (h : (s++p).Perm w) : diff (movie p s)=s.map delta := by
    induction s generalizing p with
    | nil => rfl
    | cons a s ih =>
      have eq : ((s++p)++[a]).Perm ((a::s)++p) := List.perm_append_comm
      have next : (s++(p++[a])).Perm w := by rw [←List.append_assoc]; exact eq.trans h
      obtain ⟨t,mt⟩ := start (p++[a]) s
      have rec' := ih (p++[a]) next; rw [mt] at rec'
      have d := turn a (s++p)
      have same (f : Nat → Bool) : ((a::s)++p).countP f=w.countP f := h.countP_eq f
      change List.zipWith _ _ _=_ at rec'
      change diff (_::movie (p++[a]) s)=_; rw [mt]
      dsimp only [diff,List.tail_cons,List.zipWith_cons_cons]
      rw [List.map_cons,List.cons.injEq]; constructor
      · rw [←List.append_assoc]
        have e : drift (a::(s++p)) a=delta a := by
          change (((a::s)++p).countP _ : Int)-(((a::s)++p).countP _ : Int)=_
          rw [same,same]
        exact d.trans e
      · exact rec'
  let unit := fun x a : Nat => (if a<x then (1:Int) else 0)-(if x<a then 1 else 0)
  have push (x a) (s : List Nat) : drift (x::s) a=drift s a+unit x a := by
    by_cases l : a<x <;> by_cases r : x<a <;> simp [drift,unit,l,r] <;> ring
  have strict (s : List Nat) (a b) (lt : a<b) :
      drift s b ≤ drift s a ∧ (a ∈ s → drift s b < drift s a) := by
    induction s with
    | nil => simp [drift]
    | cons x s ih =>
      rw [push,push]; have weak : unit x b ≤ unit x a := by dsimp [unit]; split_ifs <;> omega
      constructor
      · exact add_le_add ih.1 weak
      · intro mem; rcases List.mem_cons.mp mem with rfl|m
        · have sharp : unit a b < unit a a := by dsimp [unit]; split_ifs <;> omega
          exact add_lt_add_of_le_of_lt ih.1 sharp
        · exact add_lt_add_of_lt_of_le (ih.2 m) weak
  refine ⟨loop' w [] (by simp),?_⟩; intro a am b bm
  have ab := fun h : a<b => (strict w a b h).2 am
  have ba := fun h : b<a => (strict w b a h).2 bm
  change (_ ↔ drift w b<drift w a) ∧ (_ ↔ drift w a=drift w b)
  rcases lt_trichotomy a b with h|rfl|h
  · have q := ab h; omega
  · simp
  · have q := ba h; omega

end RotationOrder
