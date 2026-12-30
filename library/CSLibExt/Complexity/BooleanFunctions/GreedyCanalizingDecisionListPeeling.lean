/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # Recognizing literal decision lists by peeling constant slices -/

@[expose] public section
namespace CanalList
open Finset Function

/-- **A literal list reads tests in order until a trigger returns its prescribed bit.**
A row consists of a variable, a trigger value, and a returned value. The final bit
is used when no row triggers. The semantics also permits redundant and repeated tests.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean inputs. This
decision-list representation is local. Defined here. -/
def eval {I : Type*} (d : Bool) : List (I × Bool × Bool) → (I → Bool) → Bool
  | [],_ => d | (i,b,c)::s,x => if x i=b then c else eval d s x

/-- **Fixing a slice substitutes one specified Boolean input everywhere in a table.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean tables. Defined
here. -/
def slice {I : Type*} [DecidableEq I] (f : (I → Bool) → Bool) (i : I) (b : Bool) :=
  fun x => f (update x i b)

/-- **An essential coordinate has a setting of the other bits at which changing it matters.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean inputs.
Defined here. -/
def Essential {I : Type*} [DecidableEq I] (f : (I → Bool) → Bool) (i : I) :=
  ∃ x,slice f i false x≠slice f i true x

open scoped Classical in
/-- **At a nonconstant table, every constant-slice choice is safe for list recognition and
removes exactly one variable.**
At a nonconstant table, any slice returning a fixed bit can serve as the first test.
The opposite slice is representable exactly when the full table is. Its essential
variables are the old ones except that test. A nonconstant representable table always
has such a slice. The shortest length is the essential-variable count and is attained
without any repeated variable, even when comparison lists may repeat tests.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean functions. The
recognition and optimality claims are local. Proved here. -/
theorem greedy {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :
    let Has := fun h => ∃ d s,eval d s=h
    let flat := fun (h : (I → Bool) → Bool) => ∃ c,∀ x,h x=c
    let E := fun h => univ.filter (Essential h)
    (Has f → ¬flat f → ∃ i b c,∀ x,slice f i b x=c) ∧
    (¬flat f → ∀ i b c,(∀ x,slice f i b x=c) →
      (Has f ↔ Has (slice f i (!b))) ∧ i ∈ E f ∧ E (slice f i (!b))=(E f).erase i) ∧
    (Has f → (∃ d s,eval d s=f ∧ (s.map Prod.fst).Nodup ∧ s.length=(E f).card) ∧
      ∀ d s,eval d s=f → (E f).card ≤ s.length) := by
  classical
  intro Has flat E
  have split {h : (I → Bool) → Bool} (i b c) (same : ∀ x,slice h i b x=c) {d s}
      (tail : eval d s=slice h i (!b)) : eval d ((i,b,c)::s)=h := by
    funext x; by_cases trig : x i=b
    · have e := same x; change h (update x i b)=c at e
      rw [←trig,update_eq_self] at e; simpa only [eval,ite_eq_left trig] using e.symm
    · have off : x i=(!b) := by cases e : x i <;> cases b <;> simp_all
      simp only [eval,ite_eq_right trig,tail,slice,←off,update_eq_self]
  have project (d : Bool) (s : List (I × Bool × Bool)) (j : I) (v : Bool) :
      Has (slice (eval d s) j v) := by
    induction s with
    | nil => exact ⟨d,[],rfl⟩
    | cons rule s ih =>
      obtain ⟨i,b,c⟩ := rule; obtain ⟨d',t,rep⟩ := ih
      by_cases eq : i=j
      · subst i; by_cases hit : v=b
        · exact ⟨c,[],by funext x; simp [slice,eval,hit]⟩
        · exact ⟨d',t,by funext x; simpa [slice,eval,hit] using congrFun rep x⟩
      · exact ⟨d',(i,b,c)::t,by funext x; simp [slice,eval,rep,update_of_ne eq]⟩
  have peel {h : (I → Bool) → Bool} (nf : ¬flat h) i b c (eq : ∀ x,slice h i b x=c) :
      (Has h ↔ Has (slice h i (!b))) ∧ i ∈ E h ∧ E (slice h i (!b))=(E h).erase i := by
    have ind : i ∈ E h := by
      by_contra miss; have no : ¬Essential h i := fun m => miss (mem_filter.mpr ⟨mem_univ _,m⟩)
      apply nf; refine ⟨c,?_⟩; intro x
      have a := eq x
      have z : slice h i false x=slice h i true x := by by_contra ne; exact no ⟨x,ne⟩
      have self : slice h i (x i) x=h x := by simp [slice]
      cases v : x i <;> cases b <;> simp [v] at self <;> grind
    refine ⟨⟨fun ⟨d,s,e⟩ => e ▸ project d s i (!b),fun ⟨d,s,t⟩ => ⟨d,_,split i b c eq t⟩⟩,ind,?_⟩
    ext j; simp only [E,mem_filter,mem_univ,true_and,mem_erase]; by_cases same : j=i
    · subst j; simp [Essential,slice,update_idem]
    · rw [and_iff_right same]; constructor
      · rintro ⟨x,hit⟩; exact ⟨update x i (!b),by simpa only [slice,update_comm same] using hit⟩
      · rintro ⟨x,hit⟩; have off : x i≠b := by
          intro trig; apply hit
          have first (v : Bool) : slice h j v x=c := by
            have e := eq (update x j v); dsimp only [slice] at *
            have keep : (update x j v) i=x i := update_of_ne (Ne.symm same) ..
            rw [←trig,←keep,update_eq_self] at e
            exact e
          rw [first,first]
        have xb : x i=(!b) := by cases e : x i <;> cases b <;> simp_all
        refine ⟨x,?_⟩; simpa only [slice,update_comm same,←xb,update_eq_self] using hit
  have existsTest {h : (I → Bool) → Bool} (rep : Has h) (nf : ¬flat h) :
      ∃ i b c,∀ x,slice h i b x=c := by
    obtain ⟨d,s,rfl⟩ := rep; cases s with
    | nil => exact (nf ⟨d,fun _ => rfl⟩).elim
    | cons r s => obtain ⟨i,b,c⟩ := r; exact ⟨i,b,c,fun x => by simp [slice,eval]⟩
  have absent (d : Bool) (s : List (I × Bool × Bool)) (j) (no : j ∉ s.map Prod.fst) :
      ¬Essential (eval d s) j := by
    rintro ⟨x,hit⟩; apply hit; clear hit; induction s with
    | nil => rfl
    | cons r s ih => obtain ⟨i,b,c⟩ := r; simp only [List.map_cons,List.mem_cons,not_or] at no
                     have e := ih no.2; dsimp only [slice] at e
                     simp only [slice,eval,update_of_ne (Ne.symm no.1),e]
  have make (n) (h : (I → Bool) → Bool) (size : (E h).card=n) (rep : Has h) :
      ∃ d s,eval d s=h ∧ (s.map Prod.fst).Nodup ∧ s.length=n ∧ ∀ i ∈ s.map Prod.fst,i ∈ E h := by
    induction n using Nat.strong_induction_on generalizing h with | ind n rec =>
      by_cases const : flat h
      · obtain ⟨c,eq⟩ := const; have empty : E h=∅ := by
          ext i; simp [E,Essential,slice,eq]
        exact ⟨c,[],funext (fun x => (eq x).symm),by simp,by simp [←size,empty],by simp⟩
      · obtain ⟨i,b,c,eq⟩ := existsTest rep const
        obtain ⟨iff',im,er⟩ := peel const i b c eq
        have less := card_erase_lt_of_mem im
        obtain ⟨d,s,t,uniq,len,support⟩ := rec _ (by rw [er,←size]; exact less) _ rfl (iff'.1 rep)
        refine ⟨d,(i,b,c)::s,split i b c eq t,?_,?_,?_⟩
        · simp only [List.map_cons,List.nodup_cons]; refine ⟨?_,uniq⟩
          intro z; have m := support i z; rw [er] at m; simp at m
        · rw [List.length_cons,len,er,card_erase_of_mem im,←size]
          have := card_pos.mpr ⟨i,im⟩; omega
        · intro v vm; rcases List.mem_cons.mp vm with rfl|m
          · exact im
          · have inE := support v m; rw [er] at inE; exact (mem_erase.mp inE).2
  refine ⟨existsTest,peel,?_⟩; intro rep; obtain ⟨d,s,r,nd,l,_⟩ := make _ f rfl rep
  refine ⟨⟨d,s,r,nd,l⟩,?_⟩; rintro d s rfl
  have sub : E (eval d s) ⊆ (s.map Prod.fst).toFinset := by
    intro i im; by_contra bad; exact absent d s i (by simpa using bad) (mem_filter.mp im).2
  exact (card_le_card sub).trans (by simpa using List.toFinset_card_le (s.map Prod.fst))

end CanalList
