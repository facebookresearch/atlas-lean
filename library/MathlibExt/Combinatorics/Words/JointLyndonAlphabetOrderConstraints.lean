/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.LyndonWord
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Choosing one alphabet order for a family of rotation minima -/

@[expose] public section
namespace LyndonAlphabet
open Finset

/-- **The first unequal symbols of two words impose a directed alphabet comparison.**
When aligned equal-length words coincide there is no mismatching pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, finite factors and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. The extraction rule is local. Defined here. -/
def mismatch {I : Type*} [DecidableEq I] : List I → List I → Option (I × I)
  | x::xs,y::ys => if x=y then mismatch xs ys else some (x,y)
  | _,_ => none

/-- **First mismatches determine all common alphabet orders for strict rotation minima.**
A rotation of a word $w$ by $0<k<|w|$ letters that is identical to $w$, or an empty candidate,
precludes a strict minimum. Otherwise retain the directed comparison from each first mismatch.
Over a finite alphabet, a natural ranking with distinct values works precisely when it orders all
these pairs. Such a ranking exists if and only if every nonempty remaining set of labels has one
with no incoming comparison from that set. Isolated and unused symbols are included in the
ranking.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, finite factors and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words. The inverse alphabet test and construction are local. Proved here. -/
theorem alphabet {I : Type*} [Finite I] [DecidableEq I] (W : Finset (List I)) :
    let req := fun x y => ∃ w ∈ W,∃ k,0 < k ∧ k < w.length ∧ mismatch w (w.rotate k)=some (x,y)
    let good := ∀ w ∈ W,w ≠ [] ∧ ∀ k,0 < k → k < w.length → mismatch w (w.rotate k) ≠ none
    let fits := fun r : I → Nat => ∀ w ∈ W,MetaMathlibExt.IsLyndonWord (w.map r)
    (∀ r,Function.Injective r → (fits r ↔ good ∧ ∀ x y,req x y → r x < r y)) ∧
      ((∃ r,Function.Injective r ∧ fits r) ↔ good ∧
        ∀ S : Finset I,S.Nonempty → ∃ x ∈ S,∀ y ∈ S,¬req y x) := by
  classical
  let := Fintype.ofFinite I
  intro req good fits
  have lex' (r : I → Nat) (inj : Function.Injective r) (u v : List I) (len : u.length=v.length) :
      u.map r<v.map r ↔ ∃ x y,mismatch u v=some (x,y) ∧ r x<r y := by
    induction u generalizing v with
    | nil => have e : v=[] := List.length_eq_zero_iff.mp len.symm; simp [e,mismatch]
    | cons x u ih => cases v with
      | nil => simp at len
      | cons y v => by_cases eq : x=y
                    · subst y
                      simpa [mismatch,List.cons_lt_cons_iff] using ih v (by simpa using len)
                    · have diff := inj.ne eq; simp [mismatch,eq,List.cons_lt_cons_iff,diff]
  have characterize r (inj : Function.Injective r) : fits r ↔ good ∧ ∀ x y,req x y → r x<r y := by
    have test w k := lex' r inj w (w.rotate k) (List.length_rotate ..).symm
    constructor
    · intro ok; constructor
      · intro w m; obtain ⟨ne,rot⟩ := ok w m; refine ⟨by intro e; subst w; exact ne rfl,?_⟩
        intro k pos cap no; have lt := rot k pos (by simpa using cap)
        rw [←List.map_rotate] at lt; obtain ⟨x,y,e,_⟩ := (test w k).1 lt; simp_all
      · rintro x y ⟨w,m,k,pos,cap,e⟩; have lt := (ok w m).2 k pos (by simpa using cap)
        rw [←List.map_rotate] at lt; obtain ⟨a,b,z,le⟩ := (test w k).1 lt; rw [e] at z
        cases z; exact le
    · rintro ⟨clean,ordered⟩ w wm; obtain ⟨ne,has⟩ := clean w wm
      refine ⟨by simpa using ne,?_⟩; intro k pos cap; rw [←List.map_rotate]
      apply (test w k).2; have bound : k<w.length := by simpa using cap
      cases e : mismatch w (w.rotate k) with
      | none => exact (has k pos bound e).elim
      | some p => exact ⟨p.1,p.2,rfl,ordered _ _ ⟨w,wm,k,pos,bound,e⟩⟩
  refine ⟨characterize,?_⟩; constructor
  · rintro ⟨r,inj,ok⟩; obtain ⟨clean,edge⟩ := (characterize _ inj).1 ok
    refine ⟨clean,?_⟩; intro S ne; obtain ⟨x,xm,least⟩ := exists_min_image S r ne
    exact ⟨x,xm,fun y ym arc => (least y ym).not_gt (edge _ _ arc)⟩
  · rintro ⟨clean,src⟩
    have order (S : Finset I) : ∃ f : I → Nat,Set.InjOn f ↑S ∧
        ∀ x ∈ S,∀ y ∈ S,req x y → f x<f y := by
      induction S using Finset.strongInductionOn with | _ S ih =>
        by_cases emp : S=∅
        · subst S; exact ⟨fun _ => 0,by simp,by simp⟩
        obtain ⟨x,xm,first⟩ := src S (nonempty_iff_ne_empty.mpr emp)
        obtain ⟨g,inj,inc⟩ := ih _ (erase_ssubset xm)
        let f := fun j => if j=x then 0 else g j+1
        refine ⟨f,?_,?_⟩
        · intro a am b bm eq; by_cases ax : a=x
          · by_cases bx : b=x
            · exact ax.trans bx.symm
            · simp [f,ax,bx] at eq
          · by_cases bx : b=x
            · simp [f,ax,bx] at eq
            · apply inj (mem_erase.mpr ⟨ax,am⟩) (mem_erase.mpr ⟨bx,bm⟩)
              simpa only [f,ite_eq_right ax,ite_eq_right bx,Nat.add_right_cancel_iff] using eq
        · intro a am b bm arc; have bx : b ≠ x := fun e => first a am (e ▸ arc)
          by_cases ax : a=x
          · simp [f,ax,bx]
          · have e := inc _ (mem_erase.mpr ⟨ax,am⟩) _ (mem_erase.mpr ⟨bx,bm⟩) arc; simp [f,ax,bx,e]
    obtain ⟨r,inj,inc⟩ := order univ
    have injective : Function.Injective r := fun _ _ => inj (mem_univ _) (mem_univ _)
    exact ⟨r,injective,
      (characterize _ injective).2 ⟨clean,fun x y => inc x (mem_univ _) y (mem_univ _)⟩⟩

end LyndonAlphabet
