/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Functional normalization of stuck-at faults in read-once AND/OR formulas -/

@[expose] public section
namespace StuckNorm
open Finset

/-- **A fork is labelled by its absorbing value, false for AND and true for OR.**
Inputs at distinct leaves are independently assignable, even when their subtrees
have identical shape.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies AND and OR gates. The
read-once shape is local. Defined here. -/
inductive Tree where
  | pin | gate (absorbs : Bool) (left right : Tree)

/-- **A leaf assignment is a bit at each separate input occurrence.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean circuit
inputs. Defined here. -/
abbrev Input : Tree → Type | .pin => Bool | .gate _ l r => Input l × Input r

private def op (a x y : Bool) := if x=a then a else y

/-- **Healthy evaluation combines the two independent child assignments.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies AND/OR evaluation.
Defined here. -/
def healthy : (t : Tree) → Input t → Bool
  | .pin,x => x | .gate a l r,(x,y) => if healthy l x=a then a else healthy r y

/-- **A fault key consists of an address and the Boolean value clamped at that address.**
False descends left and true descends right. Only addresses actually in the tree
are considered for fault classification.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the gates. The fault
experiment is local. Defined here. -/
abbrev Key := List Bool × Bool

/-- **Evaluation at a valid stuck site replaces that entire subformula by the stuck bit.**
An address extending past a leaf is ignored; it is not a candidate fault.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean evaluation.
Defined here. -/
def faulty : (t : Tree) → Key → Input t → Bool
  | _,([],b),_ => b
  | .pin,(_::_,_),x => x
  | .gate a l r,(false::v,b),(x,y) => if faulty l (v,b) x=a then a else healthy r y
  | .gate a l r,(true::v,b),(x,y) => if healthy l x=a then a else faulty r (v,b) y

/-- **The site predicate excludes addresses outside the given formula.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the formula shape.
Defined here. -/
def Site : Tree → List Bool → Prop
  | _,[] => True | .pin,_::_ => False
  | .gate _ l _,false::s => Site l s | .gate _ _ r,true::s => Site r s

/-- **Normalization moves a stuck value to the parent exactly when it absorbs there.**
After normalizing the affected child, a root clamp to the parent's absorbing bit
collapses to a root clamp at the parent. A neutral clamp stays on that child.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies AND and OR gates. The
clamp reduction is local. Defined here. -/
def norm : Tree → Key → Key
  | _,([],b) => ([],b) | .pin,(_::s,b) => (s,b)
  | .gate a l r,(d::s,b) => let k := if d then norm r (s,b) else norm l (s,b)
                            if k=([],a) then ([],a) else (d::k.1,k.2)

/-- **Leaf count is the number of separately assignable input occurrences.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input gates. Defined
here. -/
def leaves : Tree → Nat | .pin => 1 | .gate _ l r => leaves l+leaves r

private def tag (d : Bool) (p : Key) : Key := (d::p.1,p.2)
private def roots : Finset Key := {([],false),([],true)}
private def codes : Tree → Finset Key
  | .pin => roots
  | .gate a l r => roots ∪ ((codes l).erase ([],a)).image (tag false) ∪
      ((codes r).erase ([],a)).image (tag true)

/-- **Normalized keys classify faulty truth tables, of which there are twice the number of leaves.**
Two single stuck-at experiments agree on all input assignments exactly when their
normalized keys agree. The count includes both constant root behaviors. No faults
are discarded merely because they have no effect at one particular assignment.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, AND and OR gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies AND/OR gates. The
classification is local. Proved here. -/
theorem classify (t : Tree) :
    (∀ p q : Key,Site t p.1 → Site t q.1 → (faulty t p=faulty t q ↔ norm t p=norm t q)) ∧
    ∃ F : Finset (Input t → Bool),(∀ f,f ∈ F ↔ ∃ k : Key,Site t k.1 ∧ faulty t k=f) ∧
      F.card=2*leaves t := by
  classical
  have rt (s : Tree) (b : Bool) : ([],b) ∈ codes s := by
    cases s <;> cases b <;> simp [codes,roots]
  have sur (s : Tree) (b : Bool) : ∃ x,healthy s x=b := by
    induction s with
    | pin => exact ⟨b,rfl⟩
    | gate a l r il ir =>
      obtain ⟨x,e⟩ := il; obtain ⟨y,d⟩ := ir; exact ⟨(x,y),by simp [healthy,e,d]; grind⟩
  have right (a b : Bool) : op a b (!a)=b := by cases a <;> cases b <;> rfl
  have left (a b : Bool) : op a (!a) b=b := by cases a <;> cases b <;> rfl
  have absorb (a b : Bool) : op a b a=a := by simp [op]
  have sub (s : Tree) (p : Key) (v : Site s p.1) :
      norm s p ∈ codes s ∧ faulty s (norm s p)=faulty s p := by
    induction s generalizing p with
    | pin => obtain ⟨u,b⟩ := p; cases u with
             | nil => exact ⟨rt .pin b,rfl⟩
             | cons => contradiction
    | gate a l r il ir =>
      obtain ⟨u,b⟩ := p; cases u with
      | nil => exact ⟨rt ..,rfl⟩
      | cons d u => cases d
                    · obtain ⟨m,h⟩ := il (u,b) v
                      by_cases eq : norm l (u,b)=([],a)
                      · rw [eq] at h; simp only [norm,Bool.false_eq_true,ite_false,eq,ite_true]
                        refine ⟨rt ..,?_⟩; funext ⟨x,y⟩; simp [faulty,←congrFun h x]
                      · simp only [norm,Bool.false_eq_true,ite_false,ite_eq_right eq]
                        refine ⟨mem_union_left _ (mem_union_right _
                          (mem_image_of_mem _ (mem_erase.mpr ⟨eq,m⟩))),?_⟩
                        funext ⟨x,y⟩; change op a _ _=op a _ _
                        exact congrArg (op a · (healthy r y)) (congrFun h x)
                    · obtain ⟨m,h⟩ := ir (u,b) v; by_cases eq : norm r (u,b)=([],a)
                      · rw [eq] at h; simp only [norm,ite_true,eq]
                        refine ⟨rt ..,?_⟩; funext ⟨x,y⟩; simp [faulty,←congrFun h y]
                      · simp only [norm,ite_true,ite_eq_right eq]
                        refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨eq,m⟩)),?_⟩
                        funext ⟨x,y⟩; exact congrArg (op a (healthy l x)) (congrFun h y)
  have sites (s : Tree) (k) (km : k ∈ codes s) : Site s k.1 := by
    induction s generalizing k with
    | pin =>
      simp only [codes,roots,mem_insert,mem_singleton] at km; rcases km with rfl|rfl <;> trivial
    | gate a l r il ir =>
      rcases mem_union.mp km with pre|R
      · rcases mem_union.mp pre with root|L
        · simp only [roots,mem_insert,mem_singleton] at root; rcases root with rfl|rfl <;> trivial
        · obtain ⟨k,m,rfl⟩ := mem_image.mp L; exact il _ (mem_erase.mp m).2
      · obtain ⟨k,m,rfl⟩ := mem_image.mp R; exact ir _ (mem_erase.mp m).2
  have sep (s : Tree) : Set.InjOn (faulty s) (codes s) ∧ ∀ k ∈ codes s,faulty s k≠healthy s := by
    induction s with
    | pin =>
      constructor
      · intro k km h hm e
        change k ∈ roots at km; change h ∈ roots at hm
        simp only [roots,mem_insert,mem_singleton] at km hm
        rcases km with rfl|rfl <;> rcases hm with rfl|rfl <;>
          first | rfl | (have := congrFun e true; contradiction)
      · intro k km e; simp only [codes,roots,mem_insert,mem_singleton] at km
        rcases km with rfl|rfl
        · have := congrFun e true; contradiction
        · have := congrFun e false; contradiction
    | gate a l r il ir =>
      let root (b : Bool) : Input (.gate a l r) → Bool := fun _ => b
      let L (k : Key) (z : Input (.gate a l r)) := op a (faulty l k z.1) (healthy r z.2)
      let R (k : Key) (z : Input (.gate a l r)) := op a (healthy l z.1) (faulty r k z.2)
      obtain ⟨x0,l0⟩ := sur l (!a); obtain ⟨y0,r0⟩ := sur r (!a)
      obtain ⟨x1,l1⟩ := sur l a; obtain ⟨y1,r1⟩ := sur r a
      have injL {k h} (m : k ∈ codes l) (n : h ∈ codes l) (e : L k=L h) : k=h := il.1 m n (by
        funext x; simpa only [L,r0,right] using congrFun e (x,y0))
      have injR {k h} (m : k ∈ codes r) (n : h ∈ codes r) (e : R k=R h) : k=h := ir.1 m n (by
        funext y; simpa only [R,l0,left] using congrFun e (x0,y))
      have rootL {k b} (m : k ∈ (codes l).erase ([],a)) (e : L k=root b) : False := by
        have eb : a=b := by simpa only [L,root,r1,absorb] using congrFun e (x0,y1)
        have bad : faulty l k=faulty l ([],a) := by
          funext x; simpa only [L,root,r0,right,←eb,faulty] using congrFun e (x,y0)
        exact (mem_erase.mp m).1 (il.1 (mem_erase.mp m).2 (rt ..) bad)
      have rootR {k b} (m : k ∈ (codes r).erase ([],a)) (e : R k=root b) : False := by
        have eb : a=b := by simpa [R,root,l1,op] using congrFun e (x1,y0)
        have bad : faulty r k=faulty r ([],a) := by
          funext y; simpa only [R,root,l0,left,←eb,faulty] using congrFun e (x0,y)
        exact (mem_erase.mp m).1 (ir.1 (mem_erase.mp m).2 (rt ..) bad)
      have cross {k h} (m : k ∈ (codes l).erase ([],a)) (e : L k=R h) : False := by
        by_cases z : faulty r h y0=a
        · have bad : faulty l k=faulty l ([],a) := by
            funext x; simpa only [L,R,r0,right,z,absorb,faulty] using congrFun e (x,y0)
          exact (mem_erase.mp m).1 (il.1 (mem_erase.mp m).2 (rt ..) bad)
        · have z' : faulty r h y0=(!a) := by cases a <;> cases e : faulty r h y0 <;> grind
          apply il.2 k (mem_erase.mp m).2; funext x
          simpa only [L,R,r0,right,z'] using congrFun e (x,y0)
      have cases' (k) (m : k ∈ codes (.gate a l r)) : (∃ b,k=([],b)) ∨
          (∃ z ∈ (codes l).erase ([],a),k=tag false z) ∨
          ∃ z ∈ (codes r).erase ([],a),k=tag true z := by
        simp only [codes,roots,mem_union,mem_insert,mem_singleton,mem_image] at m; grind
      constructor
      · intro k km h hm e; rcases cases' _ km with ⟨b,rfl⟩|⟨k,m,rfl⟩|⟨k,m,rfl⟩ <;>
          rcases cases' _ hm with ⟨c,rfl⟩|⟨h,n,rfl⟩|⟨h,n,rfl⟩
        · exact congrArg (fun v => ([],v)) (congrFun e (x0,y0))
        · exact (rootL n e.symm).elim
        · exact (rootR n e.symm).elim
        · exact (rootL m e).elim
        · exact congrArg _ (injL (mem_erase.mp m).2 (mem_erase.mp n).2 e)
        · exact (cross m e).elim
        · exact (rootR m e).elim
        · exact (cross n e.symm).elim
        · exact congrArg _ (injR (mem_erase.mp m).2 (mem_erase.mp n).2 e)
      · intro k m e; rcases cases' _ m with ⟨b,rfl⟩|⟨k,km,rfl⟩|⟨k,km,rfl⟩
        · obtain ⟨z,eq⟩ := sur (.gate a l r) (!b); have bad := congrFun e z
          change b=healthy _ z at bad; rw [eq] at bad; cases b <;> contradiction
        · apply il.2 k (mem_erase.mp km).2; funext x
          change L k=fun z => op a (healthy l z.1) (healthy r z.2) at e
          simpa only [L,r0,right] using congrFun e (x,y0)
        · apply ir.2 k (mem_erase.mp km).2; funext y
          change R k=fun z => op a (healthy l z.1) (healthy r z.2) at e
          simpa only [R,l0,left] using congrFun e (x0,y)
  have size (s) : (codes s).card=2*leaves s := by
    induction s with
    | pin => decide
    | gate a l r il ir =>
      have inj (b) : Function.Injective (tag b) := by rintro ⟨u,i⟩ ⟨v,j⟩ e; simpa [tag] using e
      simp only [codes]; rw [card_union_of_disjoint,card_union_of_disjoint,
        card_image_of_injective _ (inj true),card_image_of_injective _ (inj false),
        card_erase_of_mem (rt l a),card_erase_of_mem (rt r a)]
      · have n : roots.card=2 := by decide
        have pl := card_pos.mpr ⟨_,rt l a⟩; have pr := card_pos.mpr ⟨_,rt r a⟩
        dsimp [leaves]; omega
      all_goals first
      | solve | simp [disjoint_left,roots,tag,mem_image]
      | (simp [disjoint_left,roots,tag,mem_image]; grind)
  refine ⟨?_,(codes t).image (faulty t),?_,by rw [card_image_of_injOn (sep t).1,size]⟩
  · intro p q pv qv; obtain ⟨pm,pe⟩ := sub t p pv; obtain ⟨qm,qe⟩ := sub t q qv
    rw [←pe,←qe]; exact ⟨(sep t).1 pm qm,congrArg _⟩
  · intro f; constructor
    · rintro m; obtain ⟨k,km,rfl⟩ := mem_image.mp m; exact ⟨k,sites _ _ km,rfl⟩
    · rintro ⟨k,km,rfl⟩; exact mem_image.mpr ⟨norm t k,(sub _ _ km).1,(sub _ _ km).2⟩

end StuckNorm
