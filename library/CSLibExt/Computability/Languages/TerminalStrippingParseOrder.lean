/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-! # Simultaneous terminal stripping of an ordered full binary tree -/

@[expose] public section
namespace StripOrder
open BinaryTree

/-- **The branching order increases above its larger child exactly when the two orders tie.**
A single terminal has order zero. Internal labels carry no information in this shape model.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parse shapes. Defined here. -/
def order : BinaryTree Unit → Nat
  | nil => 0 | node _ l r => if order l=order r then order l+1 else max (order l) (order r)

/-- **A stripping round removes the current terminals and suppresses unary forks.**
A fork with two lost children becomes one new leaf. With one surviving side it is
replaced by that side. A single leaf disappears entirely.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary tree shapes. Defined here. -/
def strip : BinaryTree Unit → Option (BinaryTree Unit)
  | nil => none
  | node _ l r => some (match strip l,strip r with
    | none,none => nil | some a,none => a | none,some b => b | some a,some b => node () a b)

/-- **The perfect tree at depth zero is a leaf and higher depths duplicate the previous shape.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the two ordered child positions. Defined here. -/
def perfect : Nat → BinaryTree Unit | 0 => nil | k+1 => node () (perfect k) (perfect k)

/-- **Branching order is the exact stripping lifetime and determines the smallest leaf count.**
At order $h$, precisely $h$ rounds leave a single terminal, and a further round empties
the tree. The tree survives through round $d$ exactly for $d$ at most $h$. Its leaf
count is at least $2^h$; equality holds exactly for the perfect depth-$h$ tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
full binary parse shapes. Proved here. -/
theorem lifetime (t : BinaryTree Unit) :
    let tick := fun (u : Option (BinaryTree Unit)) => u.bind strip
    tick^[order t] (some t)=some nil ∧ tick^[order t+1] (some t)=none ∧
    (∀ d,(tick^[d] (some t)).isSome=true ↔ d≤order t) ∧
    2^order t≤t.numLeaves ∧ (2^order t=t.numLeaves ↔ t=perfect (order t)) := by
  intro tick
  have gone (v : BinaryTree Unit) : strip v=none ↔ v=nil := by cases v <;> simp [strip]
  have down (v w) (e : strip v=some w) : order v=order w+1 := by
    induction v generalizing w with
    | nil => simp [strip] at e
    | node a l r il ir =>
      cases a; rw [strip] at e; cases hl : strip l with
      | none => have := (gone l).1 hl; subst l
                cases hr : strip r with
                | none => have := (gone r).1 hr; subst r; simp [strip] at e; subst w; rfl
                | some b => simp [strip,hr] at e; subst w; simp [order,ir b hr]
      | some a => cases hr : strip r with
        | none => have := (gone r).1 hr; subst r; simp [hl,strip] at e; subst w
                  simp [order,il a hl]
        | some b => simp [hl,hr] at e; subst w; simp [order,il a hl,ir b hr]; split_ifs <;> omega
  have alive (d) (v : BinaryTree Unit) : (tick^[d] (some v)).isSome=true ↔ d≤order v := by
    induction d generalizing v with
    | zero => simp
    | succ d ih => rw [Function.iterate_succ_apply]; change ((tick^[d]) (strip v)).isSome=true ↔ _
                   cases h : strip v with
                   | none => have z := (gone _).1 h; subst v
                             have eq : tick^[d] none=none := Function.iterate_fixed (f:=tick) rfl d
                             simp [eq,order]
                   | some w => rw [ih,down v w h]; omega
  have endAt (d) (v : BinaryTree Unit) (len : order v=d) : tick^[d] (some v)=some nil := by
    induction d generalizing v with
    | zero => cases h : strip v with
              | none => rw [(gone _).1 h]; rfl
              | some w => have := down v w h; omega
    | succ d ih => rw [Function.iterate_succ_apply]; change tick^[d] (strip v)=_
                   cases h : strip v with
                   | none => rw [(gone _).1 h] at len; simp [order] at len
                   | some w => exact ih w (by rw [down v w h] at len; omega)
  have perf (k) : (perfect k).numLeaves=2^k := by
    induction k with | zero => rfl | succ k ih => simp [perfect,numLeaves,ih,pow_succ]; omega
  have bounds (v : BinaryTree Unit) : 2^order v≤v.numLeaves ∧
      (2^order v=v.numLeaves → v=perfect (order v)) := by
    induction v with
    | nil => exact ⟨by decide,fun _ => rfl⟩
    | node a l r il ir =>
      cases a; simp only [order,numLeaves]; split_ifs with eq
      · rw [←eq] at ir; rw [pow_succ]; refine ⟨by omega,?_⟩; intro e
        have hl := il.2 (by omega); have hr := ir.2 (by omega); simp only [perfect]
        exact congrArg₂ (node ()) hl hr
      · have pl : 0<(2:Nat)^order l := by positivity
        have pr : 0<(2:Nat)^order r := by positivity
        rcases le_total (order l) (order r) with le|le
        · rw [max_eq_right le]; exact ⟨by omega,fun e => False.elim (by omega)⟩
        · rw [max_eq_left le]; exact ⟨by omega,fun e => False.elim (by omega)⟩
  have e := endAt _ t rfl; refine ⟨e,?_,fun d => alive d t,(bounds t).1,⟨(bounds t).2,?_⟩⟩
  · rw [Function.iterate_succ_apply',e]; rfl
  · intro h; exact (perf (order t)).symm.trans (congrArg numLeaves h).symm

end StripOrder
