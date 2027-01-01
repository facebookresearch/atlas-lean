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

/-! # Minimum binary edge changes on an observed parse shape -/

@[expose] public section
namespace ParseChanges

/-- **A labelling fixes the observed terminal bits and charges every disagreeing tree edge.**
Its indices give the bit at the root and the number of changes strictly below it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parse shapes. Defined here. -/
inductive Label : FreeMagma Bool → Bool → Nat → Prop where
  | leaf (b) : Label (.of b) b 0
  | fork {l r a b x y} (c : Bool) : Label l a x → Label r b y →
      Label (.mul l r) c ((x+(if a=c then 0 else 1))+(y+(if b=c then 0 else 1)))

/-- **A preference is either one required bit or a tie between both bits.**
The indicator is zero exactly when the given bit belongs to the preferred set.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tree structure. Defined here. -/
def penalty (pref : Option Bool) (b : Bool) : Nat :=
  match pref with | none => 0 | some a => if a=b then 0 else 1

/-- **The binary message intersects preferred child sets, paying one when they are disjoint.**
The first component is the minimum internal change count. A tie is represented by
no preferred bit; it permits both root values.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered child positions. Defined here. -/
def score : FreeMagma Bool → Nat × Option Bool
  | .of b => (0,some b)
  | .mul l r =>
    let x := score l; let y := score r
    match x.2,y.2 with
    | none,t | t,none => (x.1+y.1,t)
    | some a,some b => if a=b then (x.1+y.1,some a) else (x.1+y.1+1,none)

/-- **The same message gives all optimal root bits and the exact bill with a prescribed parent.**
Leaves carry fixed bits. With no parent edge the optimum is the first component and
the possible root bits are exactly those of zero penalty. With a fixed parent bit,
add its penalty once. This boundary price need not be the cost of forcing the root
itself to the given bit: the new edge is allowed to change.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary trees. The edge-change objective is local. Proved here. -/
theorem boundary (t : FreeMagma Bool) :
    let v := score t
    IsLeast {k | ∃ b,Label t b k} v.1 ∧ (∀ b,Label t b v.1 ↔ penalty v.2 b=0) ∧
      ∀ p : Bool,IsLeast {k | ∃ b j,Label t b j ∧ k=j+(if b=p then 0 else 1)}
        (v.1+penalty v.2 p) := by
  intro v
  have tree (t : FreeMagma Bool) :
      (∀ b,Label t b (score t).1 ↔ penalty (score t).2 b=0) ∧
      (∀ b j,Label t b j → (score t).1≤j) ∧
      ∀ p : Bool,IsLeast {k | ∃ b j,Label t b j ∧ k=j+(if b=p then 0 else 1)}
        ((score t).1+penalty (score t).2 p) := by
    induction t with
    | ih1 a =>
      refine ⟨?_,?_,?_⟩
      · intro b; constructor
        · intro h; cases h; simp [score,penalty]
        · intro h; have e : a=b := by simpa [score,penalty] using h
          subst b; exact .leaf _
      · intro b j h; cases h; rfl
      · intro p; refine ⟨⟨a,0,.leaf _,by simp [score,penalty]⟩,?_⟩; rintro _ ⟨b,j,h,rfl⟩
        cases h; simp [score,penalty]
    | ih2 l r il ir =>
      let cost (c : Bool) := ((score l).1+penalty (score l).2 c)+((score r).1+penalty (score r).2 c)
      have exact' (c) : IsLeast {j | Label (.mul l r) c j} (cost c) := by
        obtain ⟨⟨a,x,hx,ex⟩,lx⟩ := il.2.2 c; obtain ⟨⟨b,y,hy,ey⟩,ly⟩ := ir.2.2 c
        refine ⟨?_,?_⟩
        · dsimp [cost]; rw [ex,ey]; exact .fork c hx hy
        · rintro _ h; cases h with | fork _ h g =>
            exact Nat.add_le_add (lx ⟨_,_,h,rfl⟩) (ly ⟨_,_,g,rfl⟩)
      have facts (c : Bool) : (score (.mul l r)).1≤cost c ∧
          ((score (.mul l r)).1=cost c ↔ penalty (score (.mul l r)).2 c=0) ∧
          (∀ p : Bool,(score (.mul l r)).1+penalty (score (.mul l r)).2 p≤
            cost c+(if c=p then 0 else 1)) := by
        cases x : (score l).2 <;> cases y : (score r).2 <;> cases c <;>
          (try casesm* Bool) <;> simp [score,cost,penalty,x,y,Bool.forall_bool] <;> omega
      have minP (p : Bool) : ∃ c,(score (.mul l r)).1+penalty (score (.mul l r)).2 p=
          cost c+(if c=p then 0 else 1) := by
        cases x : (score l).2 <;> cases y : (score r).2 <;> cases p <;> (try casesm* Bool) <;>
          simp [score,cost,penalty,x,y,Bool.exists_bool] <;> omega
      refine ⟨?_,fun b j h => (facts b).1.trans ((exact' _).2 h),?_⟩
      · intro b; constructor
        · intro h; exact (facts b).2.1.mp (le_antisymm (facts b).1 ((exact' _).2 h))
        · intro e; change Label (.mul l r) b (score (.mul l r)).1
          rw [(facts b).2.1.mpr e]; exact (exact' _).1
      · intro p; obtain ⟨c,e⟩ := minP p; refine ⟨⟨c,cost c,(exact' c).1,e⟩,?_⟩
        rintro _ ⟨b,j,h,rfl⟩
        exact ((facts b).2.2 p).trans (Nat.add_le_add_right ((exact' _).2 h) _)
  obtain ⟨pref,low,par⟩ := tree t
  have b : ∃ b,penalty v.2 b=0 := by
    cases e : v.2 with | none => exact ⟨false,rfl⟩ | some b => exact ⟨b,by simp [penalty]⟩
  obtain ⟨b,m⟩ := b; exact ⟨⟨⟨b,(pref _).2 m⟩,fun _ ⟨c,h⟩ => low _ _ h⟩,pref,par⟩

end ParseChanges
