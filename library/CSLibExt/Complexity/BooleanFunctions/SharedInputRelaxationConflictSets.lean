/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Tying repeated input occurrences in a relaxed Boolean evaluator -/

@[expose] public section
namespace InputTies
open Finset

/-- **An occurrence assignment conflicts at a label if it assigns both bits to that label.**
Two different occurrences of a shared input may disagree only in the relaxed model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and formulas, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives circuits over Boolean
inputs. Defined here. -/
def conflicts {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (name : J → I)
    (b : J → Bool) := univ.filter (fun i => ∃ j k,name j=i ∧ name k=i ∧ b j≠b k)

/-- **A verdict is available when some admissible occurrence assignment produces it.**
A partial input pins any labels with prescribed values. Within each selected tied
label all occurrence bits must agree, whether or not that label is pinned.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and formulas, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean input
evaluation. Defined here. -/
def Allows {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (name : J → I)
    (gate : (J → Bool) → Bool) (pin : I → Option Bool) (S : Finset I) (v : Bool) :=
  ∃ b,(∀ j z,pin (name j)=some z → b j=z) ∧ gate b=v ∧ Disjoint S (conflicts name b)

/-- **Removing a relaxed verdict requires exactly the ties hitting every contrary conflict set.**
For an arbitrary Boolean evaluator on finitely many occurrences of finitely many labels, full
sharing gives exactly the verdicts of ordinary label assignments extending the partial input. A
proposed set is inclusion-minimal for excluding a verdict precisely when it excludes it and each
of its ties has a witness whose conflicts meet the set only there. A verdict that is unavailable
even when no labels are tied needs no ties; one attained by an ordinary label assignment extending
the partial input cannot be excluded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and formulas, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean circuits and
formulas. Proved here. -/
theorem criterion {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (name : J → I)
    (gate : (J → Bool) → Bool) (pin : I → Option Bool) (S : Finset I) (v : Bool) :
    let admiss := fun b : J → Bool => (∀ j z,pin (name j)=some z → b j=z) ∧ gate b=v
    (Allows name gate pin univ v ↔ ∃ a : I → Bool,
      (∀ i z,pin i=some z → a i=z) ∧ gate (a ∘ name)=v) ∧
    (¬Allows name gate pin S v ↔ ∀ b,admiss b → (S ∩ conflicts name b).Nonempty) ∧
    ((¬Allows name gate pin S v ∧ ∀ T ⊂ S,Allows name gate pin T v) ↔
      ¬Allows name gate pin S v ∧ ∀ i ∈ S,∃ b,admiss b ∧ S ∩ conflicts name b={i}) := by
  classical
  intro admiss
  have cm (b : J → Bool) (i : I) : i ∈ conflicts name b ↔ ∃ j k,name j=i ∧ name k=i ∧ b j≠b k := by
    simp [conflicts]
  have rep : Allows name gate pin univ v ↔
      ∃ a : I → Bool,(∀ i z,pin i=some z → a i=z) ∧ gate (a ∘ name)=v := by
    constructor
    · rintro ⟨b,bp,ev,ok⟩
      let a (i : I) := if h : ∃ j,name j=i then b h.choose else (pin i).getD false
      have ext (j) : a (name j)=b j := by
        have ex : ∃ k,name k=name j := ⟨j,rfl⟩; dsimp [a]; rw [dite_eq_left ex]; by_contra bad
        apply disjoint_left.mp ok (mem_univ (name j)); exact (cm ..).2 ⟨_,j,ex.choose_spec,rfl,bad⟩
      refine ⟨a,?_,?_⟩
      · intro i z h; by_cases use : ∃ j,name j=i
        · rw [←use.choose_spec,ext]; apply bp; rw [use.choose_spec,h]
        · simp [a,use,h]
      · have e : a ∘ name=b := funext ext; rw [e,ev]
    · rintro ⟨a,ap,ev⟩; refine ⟨a ∘ name,fun j z h => ap _ _ h,ev,?_⟩
      apply disjoint_left.mpr; intro i _ ci; obtain ⟨j,k,h,g,ne⟩ := (cm ..).1 ci; simp [h,g] at ne
  have iffHit (T : Finset I) : ¬Allows name gate pin T v ↔
      ∀ b,admiss b → (T ∩ conflicts name b).Nonempty := by
    simp only [Allows,admiss,not_exists,not_and,nonempty_iff_ne_empty,
      Finset.disjoint_iff_inter_eq_empty]
    tauto
  refine ⟨rep,iffHit S,?_⟩; constructor
  · rintro ⟨no,small⟩; refine ⟨no,?_⟩; intro i im
    obtain ⟨b,pin',ev,dis⟩ := small (S.erase i) (erase_ssubset im)
    have hb : admiss b := ⟨pin',ev⟩; obtain ⟨j,jm⟩ := (iffHit S).1 no b hb
    have only (k) (km : k ∈ S ∩ conflicts name b) : k=i := by
      by_contra ne
      exact disjoint_left.mp dis (mem_erase.mpr ⟨ne,(mem_inter.mp km).1⟩) (mem_inter.mp km).2
    refine ⟨b,hb,?_⟩; have eq := only j jm; subst j; ext k; constructor
    · intro m; simpa using only k m
    · intro m; obtain rfl := mem_singleton.mp m; exact jm
  · rintro ⟨no,one⟩; refine ⟨no,?_⟩; intro T sub
    obtain ⟨i,im,miss⟩ := exists_of_ssubset sub; obtain ⟨b,hb,hit⟩ := one i im
    refine ⟨b,hb.1,hb.2,disjoint_left.mpr ?_⟩; intro j jm bad
    have m : j ∈ S ∩ conflicts name b :=
      mem_inter.mpr ⟨(Finset.ssubset_iff_subset_ne.mp sub).1 jm,bad⟩
    rw [hit,mem_singleton] at m; exact miss (m ▸ jm)

/-- **A tie difference compares reports before and after tying one additional label.**
Successive differences may be requested even at repeated labels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and formulas, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean inputs.
Defined here. -/
def delta {I : Type*} [DecidableEq I] (f : Finset I → Int) : List I → Finset I → Int
  | [],S => f S | i::l,S => delta f l S-delta f l (insert i S)

/-- **Tie-count differences recover the exact multiplicity of each conflict signature.**
Count the admissible occurrence assignments giving the requested verdict after each
possible choice of ties. For any requested conflict set, tie all other labels and take
one difference for each requested label. The result counts exactly the assignments with
that conflict set, without assuming one occurrence per label or an unpinned input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and formulas, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean input
evaluation. Proved here. -/
theorem inventory {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (name : J → I)
    (gate : (J → Bool) → Bool) (pin : I → Option Bool) (v : Bool) (labels : List I) :
    let _ := Classical.decEq J
    let admiss := fun b : J → Bool => (∀ j z,pin (name j)=some z → b j=z) ∧ gate b=v
    let tally := fun S : Finset I => ((univ.filter (fun b => admiss b ∧
      Disjoint S (conflicts name b))).card : Int)
    delta tally labels labels.toFinsetᶜ=
      (univ.filter (fun b => admiss b ∧ conflicts name b=labels.toFinset)).card := by
  classical
  intro _ admiss tally
  let C := fun b : J → Bool => conflicts name b
  have expand (l : List I) (S : Finset I) : delta tally l S=
      (univ.filter (fun b => admiss b ∧ Disjoint S (C b) ∧ l.toFinset ⊆ C b)).card := by
    induction l generalizing S with
    | nil => simp [delta,tally,C]
    | cons i l ih =>
      rw [delta,ih,ih]; simp only [card_filter,Nat.cast_sum, List.toFinset_cons,←sum_sub_distrib]
      apply sum_congr rfl; intro b _; by_cases a : admiss b <;> by_cases d : Disjoint S (C b) <;>
        by_cases m : i ∈ C b <;> by_cases sub : l.toFinset ⊆ C b <;>
        simp [a,d,m,sub,disjoint_insert_left,insert_subset_iff]
  rw [expand]; congr 2; ext b; simp only [mem_filter,mem_univ,true_and]; constructor
  · rintro ⟨h,dis,sub⟩; exact ⟨h,Subset.antisymm (by
      intro i m; by_contra no; exact disjoint_left.mp dis (mem_compl.mpr no) m) sub⟩
  · rintro ⟨h,e⟩; change C b=_ at e; rw [e]; refine ⟨h,disjoint_left.mpr ?_,Subset.rfl⟩
    intro i notm m; exact (mem_compl.mp notm) m

end InputTies
