/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # All equivalent first-active priority orders -/

@[expose] public section
namespace PriorityBits
open Finset

/-- **A priority list returns the label of the first active entry, or the default.**
Activity is supplied separately from the Boolean output labels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean path
decisions. Defined here. -/
def scan {I : Type*} [DecidableEq I] (out : I → Bool) (d : Bool) (on : Finset I) : List I → Bool
  | [] => d | i::s => if i ∈ on then out i else scan out d on s

/-- **One commutation exchanges neighboring entries with the same output label.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives conditional tests.
Defined here. -/
def Swap {I : Type*} (out : I → Bool) (p q : List I) :=
  ∃ l a b r,out a=out b ∧ p=l++a::b::r ∧ q=l++b::a::r

/-- **Two duplicate-free orders of the same entries, with common labels and default, agree exactly
when equal-output commutations connect them.** The two lists are duplicate-free orders of the same
bits, with the same output for each bit and the same default. Testing all active sets of at most two
bits already decides equality on every finite active set. The characterization includes constant
labels, empty lists and unused external bits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives binary tests in a
decision tree. Proved here. -/
theorem equivalence {I : Type*} [DecidableEq I] (out : I → Bool) (d : Bool) (p q : List I)
    (nd : p.Nodup) (perm : p.Perm q) :
    let two := fun l r => ∀ S : Finset I,S.card≤2 → scan out d S l=scan out d S r
    ((∀ S,scan out d S p=scan out d S q) ↔ two p q) ∧
    (two p q ↔ Relation.ReflTransGen (Swap out) p q) := by
  intro two
  let reach := Relation.ReflTransGen (Swap out)
  have localEq {l r} (s : Swap out l r) (S : Finset I) : scan out d S l=scan out d S r := by
    obtain ⟨pre,a,b,z,col,rfl,rfl⟩ := s; induction pre with
    | nil => by_cases am : a ∈ S <;> by_cases bm : b ∈ S <;> simp [scan,am,bm,col]
    | cons i pre ih => simp [scan,ih]
  have global {l r} (h : reach l r) (S) : scan out d S l=scan out d S r := by
    induction h with | refl => rfl | tail _ e ih => exact ih.trans (localEq e S)
  have push {l r} (h : reach l r) (x : I) : reach (x::l) (x::r) := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => obtain ⟨pre,a,b,z,col,rfl,rfl⟩ := e; exact ih.tail ⟨x::pre,a,b,z,col,rfl,rfl⟩
  have pass (pre : List I) (a : I) (post : List I) (col : ∀ b ∈ pre,out a=out b) :
      reach (a::(pre++post)) (pre++a::post) := by
    induction pre with
    | nil => exact .refl
    | cons b pre ih => exact Relation.ReflTransGen.head ⟨[],a,b,_,col b (by simp),rfl,rfl⟩
                         (push (ih (fun i m => col i (by simp [m]))) b)
  have dropUnused (S : Finset I) (x : I) (s : List I) (abs : x ∉ s) :
      scan out d (S.erase x) s=scan out d S s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [List.mem_cons,not_or] at abs
                     simp [scan,Ne.symm abs.1,ih abs.2]
  have first (pre : List I) (z : List I) (a b : I) (notA : a ∉ pre) (bm : b ∈ pre) :
      scan out d {a,b} (pre++z)=out b := by
    induction pre with
    | nil => simp at bm
    | cons i pre ih => simp only [List.mem_cons,not_or] at notA
                       by_cases ib : i=b; · simp [ib,scan]
                       simp only [List.mem_cons] at bm
                       simp [scan,Ne.symm notA.1,ib,ih notA.2 (bm.resolve_left (Ne.symm ib))]
  have build {l r : List I} (nd : l.Nodup) (pm : l.Perm r) (ok : two l r) : reach l r := by
    induction l generalizing r with
    | nil => have e := List.perm_nil.mp pm.symm; subst r; exact .refl
    | cons a l ih =>
      have am := pm.mem_iff.mp List.mem_cons_self
      obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp am
      have rp : (a::l).Perm (a::(pre++post)) := pm.trans List.perm_middle
      have tailp := List.Perm.cons_inv rp; have nol := (List.nodup_cons.mp nd).1
      have nor := tailp.mem_iff.not.mp nol
      have nap : a ∉ pre := fun h => nor (List.mem_append_left _ h)
      have col (b) (bm : b ∈ pre) : out a=out b := by
        have h := ok {a,b} (by have := card_insert_le a {b}; simpa using this)
        simpa only [scan,mem_insert_self,ite_true,first pre (a::post) a b nap bm] using h
      have bubble := pass pre a post col
      have tailok : two l (pre++post) := by
        intro S cap; have se := card_le_card (erase_subset a S)
        have h := (ok (S.erase a) (se.trans cap)).trans (global bubble _).symm
        simpa [scan,dropUnused S a l nol,dropUnused S a (pre++post) nor] using h
      exact (push (ih (List.nodup_cons.mp nd).2 tailp tailok) a).trans bubble
  have path := fun h => build nd perm h
  exact ⟨⟨fun h S _ => h S,fun h => global (path h)⟩,⟨path,fun h S _ => global h S⟩⟩

end PriorityBits
