/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Least-cost orientations under an evaluation stack cap -/

@[expose] public section
namespace StackCap

/-- **An evaluation tree gives the cost of reversing the preferred child order at each fork.**
Left and right remain distinct operands regardless of which is visited first. The tree is
Mathlib's binary tree with the reversal cost stored at each fork; `nil` is a leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary parse shapes. -/
abbrev Tree := BinaryTree Nat

/-- **A plan chooses one order at every internal occurrence.**
Its leaf requires one slot for the result, and the second child of a fork runs with one
slot already occupied by the first child's value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary tree shapes. Defined here. -/
inductive Plan : Tree → Type where
  | leaf : Plan .nil
  | node {c l r} (rev : Bool) (a : Plan l) (b : Plan r) : Plan (.node c l r)

/-- **The profile gives peak stack occupancy and total reversal cost.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered children. Defined here. -/
def profile {t : Tree} : Plan t → Nat × Nat
  | .leaf => (1,0)
  | .node (c:=c) rev a b =>
    let x := profile a; let y := profile b
    (if rev then max y.1 (x.1+1) else max x.1 (y.1+1),x.2+y.2+if rev then c else 0)

/-- **The cost recurrence uses one fewer available slot in the second child.**
None means infeasibility, not a free reversal. Leaf inputs and intermediate results have
unit size and no subtree can be recomputed or spilled.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the underlying binary trees. Defined here. -/
def best : Tree → Nat → Option Nat
  | .nil,k => if 0<k then some 0 else none
  | .node _ _ _,0 => none
  | .node c l r,k+1 =>
    let u := (best l (k+1)).bind fun a => (best r k).map fun b => a+b
    let v := (best l k).bind fun a => (best r (k+1)).map fun b => a+b+c
    match u,v with | none,z | z,none => z | some i,some j => some (min i j)

/-- **A stack and charge budget are simultaneously attainable exactly at the computed threshold.**
When the recurrence returns a number, an actual plan attains it, not just an infimum.
Nonnegative costs may be zero, and an impossible cap rules out every orientation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes ordered binary trees. Proved here. -/
theorem optimum (t : Tree) (k B : Nat) :
    (∃ p : Plan t,(profile p).1≤k ∧ (profile p).2≤B) ↔ ∃ c,best t k=some c ∧ c≤B := by
  have pos {s : Tree} (p : Plan s) : 0<(profile p).1 := by
    induction p with | leaf => decide | node rev a b ia ib => cases rev <;> simp [profile]
  induction t generalizing k B with
  | nil => cases k with
    | zero => constructor
              · rintro ⟨p,pk,_⟩; have := pos p; omega
              · simp [best]
    | succ k => exact ⟨fun _ => ⟨0,rfl,Nat.zero_le _⟩,fun _ => ⟨.leaf,by simp [profile]⟩⟩
  | node c l r il ir => cases k with
    | zero => constructor
              · rintro ⟨p,pk,_⟩; have := pos p; omega
              · simp [best]
    | succ k =>
      have split : (∃ p : Plan (.node c l r),(profile p).1≤k+1 ∧ (profile p).2≤B) ↔
          (∃ x y,best l (k+1)=some x ∧ best r k=some y ∧ x+y≤B) ∨
          (∃ x y,best l k=some x ∧ best r (k+1)=some y ∧ x+y+c≤B) := by
        constructor
        · rintro ⟨p,peak,charge⟩; cases p with
          | node rev a b => cases rev
                            · left; simp only [profile,Bool.false_eq_true,ite_false,max_le_iff,
                                  Nat.add_le_add_iff_right,Nat.add_zero] at peak charge
                              obtain ⟨x,ex,hx⟩ := (il _ _).1 ⟨a,peak.1,le_rfl⟩
                              obtain ⟨y,ey,hy⟩ := (ir _ _).1 ⟨b,peak.2,le_rfl⟩
                              exact ⟨x,y,ex,ey,by omega⟩
                            · right; simp only [profile,ite_true,max_le_iff,
                                  Nat.add_le_add_iff_right] at peak charge
                              obtain ⟨x,ex,hx⟩ := (il _ _).1 ⟨a,peak.2,le_rfl⟩
                              obtain ⟨y,ey,hy⟩ := (ir _ _).1 ⟨b,peak.1,le_rfl⟩
                              exact ⟨x,y,ex,ey,by omega⟩
        · rintro (⟨x,y,ex,ey,h⟩|⟨x,y,ex,ey,h⟩)
          · obtain ⟨a,ak,ac⟩ := (il _ _).2 ⟨x,ex,le_rfl⟩
            obtain ⟨b,bk,bc⟩ := (ir _ _).2 ⟨y,ey,le_rfl⟩
            exact ⟨.node false a b,by simp [profile,ak,bk],by simp [profile]; omega⟩
          · obtain ⟨a,ak,ac⟩ := (il _ _).2 ⟨x,ex,le_rfl⟩
            obtain ⟨b,bk,bc⟩ := (ir _ _).2 ⟨y,ey,le_rfl⟩
            exact ⟨.node true a b,by simp [profile,ak,bk],by simp [profile]; omega⟩
      rw [split,best]; cases best l (k+1) <;> cases best r k <;> cases best l k <;>
        cases best r (k+1) <;> simp

end StackCap
