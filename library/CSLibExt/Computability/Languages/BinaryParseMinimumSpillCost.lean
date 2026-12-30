/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Minimum external spills during depth-first binary evaluation -/

@[expose] public section
namespace ParseSpill

/-- **Plans choose first-child order and whether its result is spilled, at each fork occurrence.**
Leaf plans have no decisions; the two bits at a fork name the order and the spill.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. Defined here. -/
abbrev Plan {A : Type*} : FreeMagma A → Type
  | .of _ => Unit | .mul l r => Bool × Bool × Plan l × Plan r

/-- **A first-child storage choice either keeps one slot busy or adds the spill charge.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary children. The storage rule is local. Defined here. -/
def combine (k : Nat) (spill : Bool) (fee : Nat) (a b : Nat → Option Nat) :=
  if !spill && k==0 then none else do
    let v ← a k; let w ← b (if spill then k else k-1); return v+w+(if spill then fee else 0)

/-- **The bill is absent when a plan tries to retain a result without a free scratch slot.**
The accumulator is separate. The first child uses all available slots. Spilling its
result costs the specified price for that subtree and releases the scratch space;
retaining it costs nothing and takes one slot during the second child's traversal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary children. The evaluation prices are local. Defined here. -/
def bill {A : Type*} (fee : FreeMagma A → Nat) : (t : FreeMagma A) → Plan t → Nat → Option Nat
  | .of _,_,_ => some 0
  | .mul l r,(order,spill,x,y),k =>
      if order then combine k spill (fee r) (bill fee r y) (bill fee l x)
      else combine k spill (fee l) (bill fee l x) (bill fee r y)

/-- **The optimum tests both child orders and both ways to store the first result.**
Spilling is always available. Retention becomes a competing choice only when the
current scratch budget is positive. Both child plans still finish without recomputation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the binary shape. The scratch optimization is local. Defined here. -/
def best {A : Type*} (fee : FreeMagma A → Nat) : FreeMagma A → Nat → Nat
  | .of _,_ => 0
  | .mul l r,k =>
    let spill := best fee l k+best fee r k+min (fee l) (fee r)
    if k=0 then spill else min spill
      (min (best fee l k+best fee r (k-1)) (best fee r k+best fee l (k-1)))

/-- **The no-spill threshold is the least scratch capacity for a zero unit-price bill.**
Its leaf value is zero since a leaf needs only the accumulator. At a fork the child
run second needs its own capacity plus the one occupied slot.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse trees. The resource measure is local. Defined here. -/
def threshold {A : Type*} : FreeMagma A → Nat
  | .of _ => 0
  | .mul l r => min (max (threshold l) (threshold r+1)) (max (threshold r) (threshold l+1))

/-- **The recurrence gives the minimum bill and the exact zero-cost scratch threshold.**
The price can vary by which subtree is saved. On a fixed tree any feasible schedule
incurs at least the displayed optimum and some plan incurs exactly that amount. With
unit prices the exact zero region is recovered even when zero scratch slots are given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary rules. Both optimization claims are local. Proved here. -/
theorem optimum {A : Type*} (fee : FreeMagma A → Nat) (t : FreeMagma A) (k : Nat) :
    IsLeast {n | ∃ p : Plan t,bill fee t p k=some n} (best fee t k) ∧
      (best (fun _ => 1) t k=0 ↔ threshold t ≤ k) := by
  have price (s : FreeMagma A) (b : Nat) : IsLeast {n | ∃ p : Plan s,bill fee s p b=some n}
      (best fee s b) := by
    induction s generalizing b with
    | ih1 a => refine ⟨⟨(),rfl⟩,?_⟩; rintro _ ⟨p,h⟩; exact Nat.zero_le _
    | ih2 l r il ir =>
      change IsLeast {n | ∃ p : Plan (.mul l r),bill fee (.mul l r) p b=some n}
        (best fee (.mul l r) b)
      obtain ⟨x,hx⟩ := (il b).1; obtain ⟨y,hy⟩ := (ir b).1
      obtain ⟨x',hx'⟩ := (il (b-1)).1; obtain ⟨y',hy'⟩ := (ir (b-1)).1
      let F := fun n => ∃ p : Plan (.mul l r),bill fee (.mul l r) p b=some n
      have spill : F (best fee l b+best fee r b+min (fee l) (fee r)) := by
        rcases le_total (fee l) (fee r) with le|le
        · exact ⟨(false,true,x,y),by simp [bill,combine,hx,hy,min_eq_left le]⟩
        · exact ⟨(true,true,x,y),by simp [bill,combine,hx,hy,min_eq_right le,Nat.add_comm]⟩
      constructor
      · rw [best]; split_ifs with zero
        · exact spill
        · have left : F (best fee l b+best fee r (b-1)) :=
            ⟨(false,false,x,y'),by simp [bill,combine,hx,hy',zero]⟩
          have right : F (best fee r b+best fee l (b-1)) :=
            ⟨(true,false,x',y),by simp [bill,combine,hx',hy,zero]⟩
          have join {a b} (h : F a) (g : F b) : F (min a b) := by
            rcases le_total a b with e|e <;> simp_all
          exact join spill (join left right)
      · rintro n ⟨⟨dir,out,x,y⟩,h⟩
        have spec (save : Bool) (p : Nat) (L R : Nat → Option Nat) :
            combine b save p L R=some n ↔ (save=true ∨ b≠0) ∧
            ∃ u,L b=some u ∧ ∃ v,R (if save then b else b-1)=some v ∧
              u+v+(if save then p else 0)=n := by
          cases save <;> by_cases z : b=0 <;> simp [combine,z,Option.bind_eq_some_iff]
        cases dir <;> obtain ⟨room,u,hu,v,hv,eq⟩ := (spec out _ _ _).1 h
        all_goals have l := (il _).2 ⟨x,by first | exact hu | exact hv⟩
                  have r := (ir _).2 ⟨y,by first | exact hv | exact hu⟩
                  cases out <;> by_cases z : b=0 <;> simp_all [best] <;> omega
  refine ⟨price t k,?_⟩; induction t generalizing k with
  | ih1 a => simp [best,threshold]
  | ih2 l r il ir =>
    change best _ (.mul l r) k=0 ↔ threshold (.mul l r) ≤ k
    rw [best,threshold]; by_cases z : k=0
    · subst k; simp
    · simp [z,il,ir]; omega

end ParseSpill
