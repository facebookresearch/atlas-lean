/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Priced additive observations: a fixed query set suffices -/

@[expose] public section
namespace QueryKernel
open Finset StatMech.OSSS StatMech.OSSS.DecisionTree

/-- **A Boolean observation reports whether the specified additive character is nonzero.**
The character takes values in the group of order two, so its Boolean readout preserves
all distinctions in its range.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes adaptive binary
observations. Defined here. -/
def answer {V : Type*} [AddCommGroup V] (q : V →+ ZMod 2) (x : V) := decide (q x≠0)

/-- **A fixed menu subset separates the target if its common kernel lies in the target kernel.**
The observation menu is prescribed; combining several entries into a new query is not
an available operation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the binary decision-tree
setting. Defined here. -/
def Separates {V I : Type*} [AddCommGroup V] (menu : I → V →+ ZMod 2) (target : V →+ ZMod 2)
    (S : Finset I) := ∀ x,(∀ i ∈ S,menu i x=0) → target x=0

/-- **Every feasible adaptive budget can be met by a fixed finite subset of the query menu.**
On an abelian input group, a fixed homomorphic Boolean target and a menu of additive Boolean
observations are given. Each distinct index asked on one run incurs its given nonnegative price
once. A correct adaptive tree of budget $B$ exists exactly when some separating fixed finite subset
costs at most $B$. The indices asked on the zero-input path of any correct tree form a separating
subset; it costs at most $B$ when the tree has budget $B$. No assumption of independence or equal
query prices is made.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies paths in binary
decision trees. Proved here. -/
theorem budget {V I : Type*} [AddCommGroup V] [DecidableEq I] (menu : I → V →+ ZMod 2)
    (target : V →+ ZMod 2) (cost : I → Nat) (B : Nat) :
    let obs := fun x i => answer (menu i) x
    let valid := fun t : DecisionTree I => ∀ x,t.eval (obs x)=answer target x
    (∀ t,valid t → Separates menu target (t.queried (obs 0))) ∧
    ((∃ t,valid t ∧ ∀ x,(∑ i ∈ t.queried (obs x),cost i)≤B) ↔
      ∃ S,Separates menu target S ∧ (∑ i ∈ S,cost i)≤B) ∧
    ∀ S,Separates menu target S → ∃ t,valid t ∧ ∀ z : I → Bool,t.queried z=S := by
  classical
  intro obs valid
  have necessary (t : DecisionTree I) (h : valid t) :
      Separates menu target (t.queried (obs 0)) := by
    intro x zero; have eq := t.eval_eq_of_agree_on_queried (obs 0) (obs x) (by
      intro i m; simp [obs,answer,zero _ m]); rw [h,h] at eq; simpa [answer] using eq
  have sufficient (S : Finset I) (sep : Separates menu target S) :
      ∃ t,valid t ∧ ∀ z : I → Bool,t.queried z=S := by
    let decode (z : I → Bool) :=
      if h : ∃ x,∀ i ∈ S,obs x i=z i then answer target h.choose else false
    have same (x y : V) (ok : ∀ i ∈ S,obs x i=obs y i) : target x=target y := by
      apply sub_eq_zero.mp; rw [←map_sub]; apply sep; intro i m; rw [map_sub,sub_eq_zero]
      have inj : Function.Injective (fun z : ZMod 2 => decide (z≠0)) := by decide
      exact inj (ok i m)
    have compile (s : Finset I) (f : (I → Bool) → Bool) : ∃ t : DecisionTree I,
        (∀ z,t.eval z=f (fun i => if i ∈ s then z i else false)) ∧ ∀ z,t.queried z=s := by
      induction s using Finset.induction_on generalizing f with
      | empty => exact ⟨.leaf (f (fun _ => false)),by simp [eval],by simp [queried]⟩
      | @insert i s ne ih =>
        obtain ⟨l,le,lq⟩ := ih (fun z => f (Function.update z i false))
        obtain ⟨r,re,rq⟩ := ih (fun z => f (Function.update z i true))
        refine ⟨.node i r l,?_,?_⟩
        · intro z; cases v : z i <;> simp only [eval,v,Bool.false_eq_true,ite_false,ite_true,le,re]
          all_goals apply congrArg f; funext j; by_cases eq : j=i <;> simp [eq,v]
        · intro z; cases v : z i <;> simp [queried,v,rq,lq]
    obtain ⟨t,ev,qu⟩ := compile S decode; refine ⟨t,?_,qu⟩; intro x; rw [ev]
    let z (i : I) := if i ∈ S then obs x i else false
    have ex : ∃ y,∀ i ∈ S,obs y i=z i := ⟨x,fun i m => by simp [z,m]⟩
    have eq := same ex.choose x (fun i m => by simpa [z,m] using ex.choose_spec i m)
    change decode z=answer target x; simp [decode,ex,answer,eq]
  refine ⟨necessary,⟨?_,?_⟩,sufficient⟩
  · rintro ⟨t,ok,c⟩; exact ⟨_,necessary t ok,c 0⟩
  · rintro ⟨S,ok,cap⟩; obtain ⟨t,h,q⟩ := sufficient S ok; exact ⟨t,h,fun x => (q (obs x)) ▸ cap⟩

end QueryKernel
