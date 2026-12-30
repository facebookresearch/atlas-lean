/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Rigidity of product tables with a single sensitive axis at each point -/

@[expose] public section
namespace AxisRigid
open Function Finset

/-- **A coordinate is sensitive if some replacement of its current symbol changes the verdict.**
A coordinate is counted once irrespective of how many replacement symbols change the
output. Both the alphabet and the set of verdicts can have more than two elements.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, Boolean inputs and coordinate queries, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies coordinate queries.
The product-table sensitivity is local. Defined here. -/
def Sensitive {I A B : Type*} [DecidableEq I] (f : (I → A) → B) (x : I → A) (i : I) :=
  ∃ a,f (update x i a) ≠ f x

/-- **At most one sensitive direction per point forces one common direction on the whole product.**
A nonconstant table then factors through a single coordinate, uniquely among the
named coordinates. A changing edge propagates to every parallel copy through shifts
of the other coordinates: neither endpoint may be sensitive in a second direction.
The result includes finite products with no coordinates or a singleton alphabet.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, Boolean inputs and coordinate queries, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite input tables.
Coordinate rigidity and uniqueness are local. Proved here. -/
theorem classify {I A B : Type*} [Finite I] [DecidableEq I] (f : (I → A) → B) :
    let single := ∀ x i j,Sensitive f x i → Sensitive f x j → i=j
    let constant := ∀ x y,f x=f y
    let factor := fun i : I => ∀ x y,x i=y i → f x=f y
    single ↔ constant ∨ ∃! i,factor i := by
  classical
  let := Fintype.ofFinite I
  intro single constant factor
  have change {x : I → A} {i} {a} (diff : f (update x i a)≠f x) (one : single) (y : I → A) :
      f (update y i (x i))=f x ∧ f (update y i a)=f (update x i a) := by
    let mixed (S : Finset I) j := if j ∈ S then y j else x j
    have induction' (S : Finset I) (off : i ∉ S) :
        f (mixed S)=f x ∧ f (update (mixed S) i a)=f (update x i a) := by
      induction S using Finset.induction_on with
      | empty => simp [mixed]
      | insert j S _ ih =>
        obtain ⟨ij,is⟩ := not_or.mp (fun e => off (mem_insert.mpr e)); obtain ⟨l,r⟩ := ih is
        let u := mixed S; let v := update u i a
        have ne : f v≠f u := by simpa only [v,u,l,r] using diff
        have si : Sensitive f u i := ⟨a,ne⟩
        have back : update v i (u i)=u := by funext k; by_cases h : k=i <;> simp [v,h,update_of_ne]
        have ti : Sensitive f v i := ⟨u i,by rw [back]; exact ne.symm⟩
        have lo : f (update u j (y j))=f u := by by_contra bad; exact ij (one u i j si ⟨_,bad⟩)
        have hi : f (update v j (y j))=f v := by by_contra bad; exact ij (one v i j ti ⟨_,bad⟩)
        have e : mixed (insert j S)=update u j (y j) := by
          funext k; by_cases h : k=j <;> simp [mixed,u,h,update_of_ne]
        rw [e,update_comm (Ne.symm ij)]; exact ⟨lo.trans l,hi.trans r⟩
    let T := (univ : Finset I).erase i; have h := induction' T (notMem_erase _ _)
    have e : mixed T=update y i (x i) := by
      funext k; by_cases ki : k=i <;> simp [mixed,T,ki,update_of_ne]
    rw [e,update_idem] at h; exact h
  constructor
  · intro one; by_cases edge : ∃ x i,Sensitive f x i
    · obtain ⟨x,i,a,ne⟩ := edge; let g := fun b => f (update x i b)
      have all' (y : I → A) : f y=g (y i) := by
        let b := y i; let u := update x i b
        by_cases e : f u≠f x
        · have h := (change e one y).2; simpa only [b,update_eq_self] using h
        · let v := update x i a
          have diff : f (update v i b) ≠ f v := by
            rw [show update v i b=u from update_idem ..]
            exact fun h => ne ((not_ne_iff.mp e).symm.trans h |>.symm)
          have h := (change diff one y).2; simpa only [v,b,update_idem,update_eq_self] using h
      right; refine ⟨i,fun y z eq => (all' y).trans ((congrArg g eq).trans (all' z).symm),?_⟩
      intro j other; by_contra ji; exact ne (other _ _ (update_of_ne ji ..))
    · left; intro x y
      let mix (S : Finset I) j := if j ∈ S then y j else x j
      have h (S : Finset I) : f (mix S)=f x := by
        induction S using Finset.induction_on with
        | empty => simp [mix]
        | insert j S _ ih =>
          have e : mix (insert j S)=update (mix S) j (y j) := by
            funext k; by_cases kj : k=j <;> simp [mix,kj,update_of_ne]
          rw [e]; by_contra diff; exact edge ⟨mix S,j,y j,fun eq => diff (eq.trans ih)⟩
      simpa [mix] using (h univ).symm
  · rintro (all'|⟨j,h,_⟩) x a b ⟨v,va⟩ ⟨u,ub⟩
    · exact (va (all' _ _)).elim
    · have ax : a=j := by by_contra ne; exact va (h _ _ (update_of_ne (Ne.symm ne) ..))
      have bx : b=j := by by_contra ne; exact ub (h _ _ (update_of_ne (Ne.symm ne) ..))
      exact ax.trans bx.symm

end AxisRigid
