/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # The kernel of anonymous third-tip pruning totals -/

@[expose] public section
namespace ThirdTip
open Finset

/-- **A full binary parse with named leaves.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks and terminal positions. Defined here. -/
abbrev Tree (I : Type*) := FreeMagma I

/-- **The tip set forgets the left-to-right order but keeps the leaf names.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
parse leaves. The named-tip inventory is local. Defined here. -/
def tips {I : Type*} [DecidableEq I] : Tree I → Finset I
  | .of i => {i} | .mul l r => tips l ∪ tips r

/-- **Different occurrences must have different names.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
parse trees. The labeling convention is local. Defined here. -/
def named {I : Type*} [DecidableEq I] : Tree I → Prop
  | .of _ => True | .mul l r => Disjoint (tips l) (tips r) ∧ named l ∧ named r

/-- **The joining clade is the tip set below the first common fork.**
The arguments used in readings are distinct tips of the tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered binary forks. The joining-clade readout is local. Defined here. -/
def joinTips {I : Type*} [DecidableEq I] (i j : I) : Tree I → Finset I
  | .of a => {a}
  | .mul l r => if i ∈ tips l ∧ j ∈ tips l then joinTips i j l
    else if i ∈ tips r ∧ j ∈ tips r then joinTips i j r else tips l ∪ tips r

/-- **Root-side sizes determine the kernel of anonymous third-tip charges.**
For each tagged pair count the charge of all other tips inside its joining clade.
These are precisely the third tips that prevent the original two tags from being
a cherry after pruning to three leaves. Third-tip identities and the total charge
are not reported. Two inventories differ by a signed rational charge at each tip.
Their reports coincide exactly when the difference is constant on each root side,
the side offset vanishes on any side larger than two, and the two offsets satisfy
the displayed balance, weighted by each side size minus one. A singleton side
can be completely invisible, while two two-tip sides allow opposite offsets.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parse shapes. The third-tip charge kernel is local. Proved here. -/
theorem kernel {I : Type*} [DecidableEq I] (l r : Tree I) (d : I → ℚ) (clean : named (.mul l r)) :
    let A := tips l; let B := tips r; let total := fun (S : Finset I) => ∑ k ∈ S,d k
    let zero := fun t => ∀ i ∈ tips t,∀ j ∈ tips t,i≠j → total (joinTips i j t)=d i+d j
    zero (.mul l r) ↔ ∃ a b : ℚ,(∀ i ∈ A,d i=a) ∧ (∀ j ∈ B,d j=b) ∧
      ((A.card:ℚ)-1)*a+((B.card:ℚ)-1)*b=0 ∧ (2<A.card → a=0) ∧ (2<B.card → b=0) := by
  classical
  intro A B total zero
  have live (t : Tree I) : (tips t).Nonempty := by
    induction t using FreeMagma.rec with | of i => simp [tips] | mul l r ih _ => exact ih.mono subset_union_left
  have bounds (t : Tree I) i j (x : i ∈ tips t) (y : j ∈ tips t) :
      {i,j} ⊆ joinTips i j t ∧ joinTips i j t ⊆ tips t := by
    induction t using FreeMagma.rec with
    | of a => exact ⟨insert_subset x (singleton_subset_iff.mpr y),Subset.rfl⟩
    | mul a b ih jh =>
      dsimp only [joinTips]; split_ifs with h h
      · exact ⟨(ih h.1 h.2).1,(ih h.1 h.2).2.trans subset_union_left⟩
      · exact ⟨(jh h.1 h.2).1,(jh h.1 h.2).2.trans subset_union_right⟩
      · exact ⟨insert_subset x (singleton_subset_iff.mpr y),Subset.rfl⟩
  have parts (a b : Tree I) (dis : Disjoint (tips a) (tips b)) : zero (.mul a b) ↔
      zero a ∧ zero b ∧ ∀ i ∈ tips a,∀ j ∈ tips b,total (tips a ∪ tips b)=d i+d j := by
    constructor
    · intro z; refine ⟨?_,?_,?_⟩
      · intro i im j jm ne
        simpa [joinTips,im,jm] using z i (mem_union_left _ im) j (mem_union_left _ jm) ne
      · intro i im j jm ne; have ni := disjoint_left.mp dis.symm im
        simpa [joinTips,im,jm,ni] using z i (mem_union_right _ im) j (mem_union_right _ jm) ne
      · intro i im j jm; have ni := disjoint_left.mp dis im; have nj := disjoint_left.mp dis.symm jm
        simpa [joinTips,im,jm,ni,nj] using z i (mem_union_left _ im) j (mem_union_right _ jm)
          (fun e => ni (e ▸ jm))
    · rintro ⟨u,v,w⟩ i im j jm ne
      rcases mem_union.mp im with h|h <;> rcases mem_union.mp jm with g|g
      · simpa [joinTips,h,g] using u i h j g ne
      · simpa [joinTips,h,g,disjoint_left.mp dis h,disjoint_left.mp dis.symm g] using w i h j g
      · simpa [joinTips,h,g,disjoint_left.mp dis g,disjoint_left.mp dis.symm h,add_comm]
          using w j g i h
      · simpa [joinTips,h,g,disjoint_left.mp dis.symm h] using v i h j g ne
  have same S c (sc : ∀ i ∈ S,d i=c) : total S=(S.card:ℚ)*c := by
    dsimp [total]; rw [sum_congr rfl sc,sum_const,nsmul_eq_mul]
  have inside (t : Tree I) (nt : named t) (c : ℚ) (all : ∀ i ∈ tips t,d i=c) :
      zero t ↔ (2<(tips t).card → c=0) := by
    constructor
    · intro z big; cases t with
      | of => simp [tips] at big
      | mul a b =>
        obtain ⟨i,im⟩ := live a; obtain ⟨j,jm⟩ := live b
        have eq := ((parts _ _ nt.1).1 z).2.2 i im j jm; change total (tips (.mul a b))=_ at eq
        rw [same _ c all,all _ (mem_union_left _ im),all _ (mem_union_right _ jm)] at eq
        apply (mul_eq_zero.mp (show ((tips (.mul a b)).card-2 : ℚ)*c=0 by linarith)).resolve_left
        exact sub_ne_zero.mpr (by exact_mod_cast big.ne')
    · intro cond i im j jm ne; obtain ⟨lo,hi⟩ := bounds t i j im jm
      rw [same _ c (fun k km => all k (hi km)),all i im,all j jm]
      by_cases big : 2<(tips t).card; · simp [cond big]
      have bound := card_le_card lo; rw [card_pair ne] at bound
      have eq : (joinTips i j t).card=2 := by
        have := card_le_card hi; omega
      rw [eq]; push_cast; ring
  rw [parts _ _ clean.1]; obtain ⟨i,im⟩ := live l; obtain ⟨j,jm⟩ := live r
  constructor
  · rintro ⟨L,R,h⟩; have ref := h i im j jm
    have a x (hx : x ∈ A) : d x=d i := by linarith [h x hx j jm]
    have b x (hx : x ∈ B) : d x=d j := by linarith [h i im x hx]
    refine ⟨_,_,a,b,?_,(inside _ clean.2.1 _ a).1 L,(inside _ clean.2.2 _ b).1 R⟩
    change total (A ∪ B)=_ at ref; rw [show total (A ∪ B)=total A+total B from sum_union clean.1,
      same _ _ a,same _ _ b] at ref; linarith
  · rintro ⟨a,b,ha,hb,e,x,y⟩
    refine ⟨(inside _ clean.2.1 _ ha).2 x,(inside _ clean.2.2 _ hb).2 y,?_⟩
    intro i im j jm; change total (A ∪ B)=_
    rw [show total (A ∪ B)=total A+total B from sum_union clean.1,
      same _ _ ha,same _ _ hb,ha _ im,hb _ jm]; linarith

end ThirdTip
