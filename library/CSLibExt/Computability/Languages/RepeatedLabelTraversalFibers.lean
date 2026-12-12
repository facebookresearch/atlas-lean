/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Inverting two complete traversals with ambiguous internal labels -/

@[expose] public section
namespace TraversalFiber
open BinaryTree Finset

/-- **The two traces visit each internal label in root-first and left-first order.**
Terminal leaves contribute no label to either trace.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parse shapes. Defined here. -/
def traces {A : Type*} : BinaryTree A → List A × List A
  | nil => ([],[])
  | node a l r => (a::(traces l).1++(traces r).1,(traces l).2++a::(traces r).2)

/-- **The inverse family tries the possible inorder root positions, including repeated labels.**
For a nonempty preorder it tries each inorder root position with index below the preorder length.
Only positions carrying the first preorder label can contribute. The two lists in a recursive call
describe exactly one child, and missing or excess labels yield no tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary shapes. Defined here. -/
def trees {A : Type*} [DecidableEq A] (p q : List A) : Finset (BinaryTree A) :=
  match p with
  | [] => if q=[] then {nil} else ∅
  | a::s => (range (min q.length (s.length+1))).biUnion fun i => if q[i]?=some a then
      ((trees (s.take i) (q.take i)) ×ˢ (trees (s.drop i) (q.drop (i+1)))).image
        (fun z => node a z.1 z.2) else ∅
termination_by p.length
decreasing_by all_goals simp

/-- **The root-split sum counts each realizing tree once, even for duplicate root labels.**
The two traces characterize membership in the inverse family. For a nonempty preorder
trace, each viable root position contributes the product of the two child counts.
Distinct inorder labels imply that at most one shape realizes both traces. The two
empty traces have one realization, namely the terminal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parse shapes. Proved here. -/
theorem census {A : Type*} [DecidableEq A] (p q : List A) :
    (∀ t,t ∈ trees p q ↔ traces t=(p,q)) ∧ (q.Nodup → (trees p q).card≤1) ∧
    ∀ a s,p=a::s → (trees p q).card=∑ i ∈ range (min q.length (s.length+1)),
      if q[i]?=some a then (trees (s.take i) (q.take i)).card*
        (trees (s.drop i) (q.drop (i+1))).card else 0 := by
  classical
  have len (t : BinaryTree A) : (traces t).1.length=(traces t).2.length := by
    induction t <;> simp_all [traces]; omega
  have split {i} {a : A} {v : List A} (h : v[i]?=some a) : v.take i++a::v.drop (i+1)=v := by
    obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp h
    rw [←hb,←List.drop_eq_getElem_cons b,List.take_append_drop]
  induction n : p.length using Nat.strong_induction_on generalizing p q with | ind n ih =>
    cases p with
    | nil =>
      refine ⟨?_,?_,?_⟩
      · intro t; cases q <;> cases t <;> simp [trees,traces]
      · intro _; cases q <;> simp [trees]
      · intro a s h; cases h
    | cons a s =>
      let D := range (min q.length (s.length+1)); let L i := trees (s.take i) (q.take i)
      let R i := trees (s.drop i) (q.drop (i+1))
      let join (z : BinaryTree A × BinaryTree A) := node a z.1 z.2
      let B i := if q[i]?=some a then ((L i) ×ˢ (R i)).image join else ∅
      have eq : trees (a::s) q=D.biUnion B := by rw [trees]
      have left (i : Nat) := ih (s.take i).length (by simp at n ⊢; omega) (s.take i) (q.take i) rfl
      have right' (i : Nat) :=
        ih (s.drop i).length (by simp at n ⊢; omega) (s.drop i) (q.drop (i+1)) rfl
      have inj : Function.Injective join := by rintro ⟨l,r⟩ ⟨l',r'⟩ e; simpa [join] using e
      have size {i t} (im : i ∈ D) (tm : t ∈ B i) : ∃ l r,t=node a l r ∧ (traces l).2.length=i := by
        dsimp [B] at tm; split_ifs at tm with qa
        case neg => simp at tm
        obtain ⟨⟨l,r⟩,lr,rfl⟩ := mem_image.mp tm
        have el := (left i).1 l |>.1 (mem_product.mp lr).1; have k := mem_range.mp im
        exact ⟨l,r,rfl,by simp [el]; omega⟩
      have uniq {i j t} (im : i ∈ D) (jm : j ∈ D) (hi : t ∈ B i) (hj : t ∈ B j) : i=j := by
        obtain ⟨l,r,e,sz⟩ := size im hi; obtain ⟨l',r',f,s'⟩ := size jm hj
        rw [e] at f; cases f; exact sz.symm.trans s'
      have sound (t) : t ∈ trees (a::s) q ↔ traces t=(a::s,q) := by
        rw [eq,mem_biUnion]; constructor
        · rintro ⟨i,im,tm⟩; dsimp [B] at tm; split_ifs at tm with qa
          case neg => simp at tm
          obtain ⟨⟨l,r⟩,lr,rfl⟩ := mem_image.mp tm
          have hl := ((left i).1 l).1 (mem_product.mp lr).1
          have hr := ((right' i).1 r).1 (mem_product.mp lr).2
          simp [join,traces,hl,hr,split qa]
        · intro h; cases t with
          | nil => simp [traces] at h
          | node b l r =>
            simp only [traces,Prod.mk.injEq] at h; obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
            let i := (traces l).2.length
            have im : i ∈ D := by simp [D,i,←len]
            refine ⟨i,im,?_⟩; dsimp only [B]; rw [ite_eq_left (by simp [i])]
            apply mem_image.mpr
            refine ⟨(l,r),mem_product.mpr ⟨((left i).1 l).2 ?_,((right' i).1 r).2 ?_⟩,rfl⟩
            · simp [i,←len l]
            · apply Prod.ext
              · simp [i,←len l]
              · simp [i,List.drop_append]
      have count : (trees (a::s) q).card=∑ i ∈ D,(B i).card := by
        rw [eq,card_biUnion]; intro i im j jm ne
        exact disjoint_left.mpr (fun t tm um => ne (uniq im jm tm um))
      refine ⟨sound,?_,?_⟩
      · intro nd; rw [card_le_one]; intro t tm v vm
        rw [eq,mem_biUnion] at tm vm; obtain ⟨i,im,tm⟩ := tm; obtain ⟨j,jm,vm⟩ := vm
        have atRoot (k : Nat) (z) (zm : z ∈ B k) : q[k]?=some a := by
          by_contra no; simp [B,no] at zm
        have qi := atRoot i t tm; have qj := atRoot j v vm
        obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp qi
        obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp qj
        have e : (⟨i,hi⟩ : Fin q.length)=⟨j,hj⟩ := nd.get_inj_iff.mp (ei.trans ej.symm)
        have eqij : i=j := congrArg Fin.val e
        subst j; dsimp only [B] at tm vm; rw [ite_eq_left qi] at tm vm
        obtain ⟨⟨l,r⟩,lr,rfl⟩ := mem_image.mp tm; obtain ⟨⟨l',r'⟩,lr',rfl⟩ := mem_image.mp vm
        have h1 := card_le_one.mp ((left i).2.1 (nd.sublist (List.take_sublist ..)))
          _ (mem_product.mp lr).1 _ (mem_product.mp lr').1
        have h2 := card_le_one.mp ((right' i).2.1 (nd.sublist (List.drop_sublist ..)))
          _ (mem_product.mp lr).2 _ (mem_product.mp lr').2
        exact congrArg join (Prod.ext h1 h2)
      · rintro _ _ ⟨⟩; rw [count]; apply sum_congr rfl; intro i _
        dsimp [B,L,R]; split_ifs <;> simp [card_image_of_injective _ inj]

end TraversalFiber
