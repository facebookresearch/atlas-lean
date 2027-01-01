/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSP
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Branching from preorder and postorder

With distinct node names, preorder and postorder determine all branching but omit the sides
of only children.
-/

@[expose] public section
namespace TraversalSide

open Cslib.Algorithms.Lean.MetricTSP (Forest)
open Cslib.Algorithms.Lean.MetricTSP.Forest (preorder)

/-- **Exit order records each node after its children and before the following siblings.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered nesting. The exit trace is local. Defined here. -/
def post {A} : Forest A → List A
  | .nil => [] | .cons a k s => post k++a::post s

/-- **Each unary node contributes one unobserved decision about its child's side.**
Index these decisions in entry order. For a binary parse a skeleton together with
one bit at each such node specifies every child slot, including empty slots.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary fork positions. The unary-side count is local. Defined here. -/
def unary {A} : Forest A → Nat
  | .nil => 0 | .cons _ k s => (match k with | .cons _ _ .nil => 1 | _ => 0)+unary k+unary s

/-- **Distinct node names make the entry and exit traces identify the entire ordered skeleton.**
In the exit trace the first entered name marks the end of its own child forest.
Its position fixes the matching split of the entry trace. Thus both child and
sibling problems have determined boundaries. Only unary-side bits remain free,
giving exactly two to the number of unary nodes many oriented histories.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parses. The reconstruction and side count are local. Proved here. -/
theorem identify {A : Type*} (t : Forest A) (distinct : (post t).Nodup) :
    let history := Σ s : Forest A,Fin (unary s) → Bool
    (∀ s,preorder s=preorder t ∧ post s=post t ↔ s=t) ∧
      Nonempty ({p : history // preorder p.1=preorder t ∧ post p.1=post t} ≃ Fin (2^unary t)) := by
  classical
  intro history
  have len (s : Forest A) : (preorder s).length=(post s).length := by
    induction s <;> simp_all [preorder,post]; omega
  have unique (s v : Forest A) (nd : (post s).Nodup)
      (p : preorder s=preorder v) (q : post s=post v) :
      s=v := by
    induction s generalizing v with
    | nil => cases v <;> simp_all [preorder]
    | cons a k s ik is =>
      cases v with
      | nil => simp [preorder] at p
      | cons b l u =>
        obtain ⟨rfl,pp⟩ := List.cons.inj p
        change preorder k ++ preorder s = preorder l ++ preorder u at pp
        change post k++a::post s=post l++a::post u at q
        change (post k++a::post s).Nodup at nd
        have nd' := q ▸ nd
        have split (x y : List A) (d : (x++a::y).Nodup) : (x++a::y).idxOf a=x.length := by
          have no : a ∉ x := by intro m; exact (List.nodup_append.mp d).2.2 a m a (by simp) rfl
          simp [List.idxOf_append_of_notMem no]
        have cut := congrArg (List.idxOf a) q; rw [split _ _ nd,split _ _ nd'] at cut
        have pc : (preorder k).length=(preorder l).length := (len k).trans (cut.trans (len l).symm)
        have pk := congrArg (List.take (preorder k).length) pp
        have ps := congrArg (List.drop (preorder k).length) pp
        have qk := congrArg (List.take (post k).length) q
        have qs := congrArg (List.drop (post k).length) q
        rw [List.take_left,List.take_left' pc.symm] at pk
        rw [List.drop_left,List.drop_left' pc.symm] at ps
        rw [List.take_left,List.take_left' cut.symm] at qk
        rw [List.drop_left,List.drop_left' cut.symm] at qs
        have lk := ik l (List.nodup_append.mp nd).1 pk qk
        have ls := is u (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2 ps (List.cons.inj qs).2
        rw [lk,ls]
  have same s : preorder s=preorder t ∧ post s=post t ↔ s=t :=
    ⟨fun h => (unique t s distinct h.1.symm h.2.symm).symm,fun e => by simp [e]⟩
  refine ⟨same,?_⟩
  let E : {p : history // preorder p.1=preorder t ∧ post p.1=post t} ≃ (Fin (unary t) → Bool) := {
    toFun := fun p => (same p.val.1).1 p.property ▸ p.val.2
    invFun := fun b => ⟨⟨t,b⟩,rfl,rfl⟩
    left_inv := by rintro ⟨⟨s,b⟩,h⟩; obtain rfl := (same s).1 h; rfl
    right_inv := fun _ => rfl }
  exact ⟨E.trans (Fintype.equivFinOfCardEq (by simp))⟩

end TraversalSide
