/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Assignment fibers of purported decision-tree transcripts -/

@[expose] public section
namespace PathLaw

/-- **A finite query tree may query the same input bit more than once.**
A branch records the coordinate inspected at that node. The output type need not be finite.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree evaluation, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines evaluation of
Boolean-input decision trees. Defined here. -/
inductive Tree (I A : Type*) where
  | stop (a : A) | ask (i : I) (l r : Tree I A)

/-- **A run returns the entire sequence of branch answers and the final output.**
Repeated coordinates receive the same answer throughout a run on a single assignment.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree evaluation, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines evaluation of
Boolean-input decision trees. Defined here. -/
def run {I A : Type*} (x : I → Bool) : Tree I A → List Bool × A
  | .stop a => ([],a)
  | .ask i l r => let z := if x i then run x r else run x l; (x i::z.1,z.2)

/-- **A well-shaped proposed transcript specifies a terminal label and the two query sets.**
The first set holds coordinates answered false and the second those answered true. A
transcript that stops before a leaf or has unused answers after a leaf is malformed.
Well-shaped transcripts may still contain incompatible repeated answers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree evaluation, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines evaluation of
Boolean-input decision trees. Defined here. -/
def inspect {I A : Type*} [DecidableEq I] : Tree I A → List Bool → Option (A × Finset I × Finset I)
  | .stop a,[] => some (a,∅,∅) | .stop _,_::_ => none | .ask _ _ _,[] => none
  | .ask i l r,b::s => (inspect (if b then r else l) s).map (fun (a,F,T) =>
      if b then (a,F,insert i T) else (a,insert i F,T))

/-- **A consistent full transcript has one freely chosen bit per unqueried coordinate.**
On a finite coordinate set, malformed answer lists have no realizing input. If the path
is well-shaped then every realizing input reaches its specified label. Its exact number
of inputs is zero if the recorded false and true sets intersect, otherwise two to the
number of coordinates outside their union. Different leaves bearing the same label are
not combined in this count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree evaluation, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines evaluation of
Boolean-input decision trees. Proved here. -/
theorem fibers {I A : Type*} [Fintype I] [DecidableEq I] (t : Tree I A) (s : List Bool) :
    let X := {x : I → Bool // (run x t).1=s}
    match inspect t s with
    | none => IsEmpty X
    | some (a,F,T) => (∀ x : X,(run x.val t).2=a) ∧
        Nat.card X=(if Disjoint F T then 2^(Fintype.card I-(F ∪ T).card) else 0) := by
  classical
  have law (u : Tree I A) (v : List Bool) (x : I → Bool) : (run x u).1=v ↔
      ∃ a F T, inspect u v=some (a,F,T) ∧ (run x u).2=a ∧
        (∀ i ∈ F,x i=false) ∧ (∀ i ∈ T,x i=true) := by
    induction u generalizing v with
    | stop a => cases v <;> simp [run,inspect]
    | ask i l r il ir => cases v with
      | nil => cases h : x i <;> simp [run,inspect,h]
      | cons b v => cases b <;> cases h : x i <;> simp [run,inspect,h,il,ir]; grind
  intro X; cases z : inspect t s with
  | none => exact ⟨fun x => by have := (law t s x.val).1 x.property; simp [z] at this⟩
  | some y => obtain ⟨a,F,T⟩ := y
              have char (x : I → Bool) : (run x t).1=s ↔
                  a=(run x t).2 ∧ (∀ i ∈ F,x i=false) ∧ (∀ i ∈ T,x i=true) := by
                simpa [z] using law t s x
              have correct (x : I → Bool) (f : ∀ i ∈ F,x i=false) (g : ∀ i ∈ T,x i=true) :
                  (run x t).1=s := by
                have drive (u : Tree I A) (v : List Bool) (a : A) (F T : Finset I)
                    (h : inspect u v=some (a,F,T)) (lo : ∀ i ∈ F,x i=false)
                    (hi : ∀ i ∈ T,x i=true) :
                    run x u=(v,a) := by
                  induction u generalizing v a F T with
                  | stop q => cases v <;> simp_all [inspect,run]
                  | ask j l r il ir => cases v with
                    | nil => simp [inspect] at h
                    | cons b v => cases b <;> simp [inspect] at h <;> grind [run]
                exact congrArg Prod.fst (drive t s a F T z f g)
              refine ⟨fun x => ((char _).1 x.property).1.symm,?_⟩; split
              next dis =>
                let U := (F ∪ T)ᶜ
                let restore (v : U → Bool) (i : I) := if f : i ∈ F then false else
                  if t : i ∈ T then true else v ⟨i,by simp [U,f,t]⟩
                let eqv : X ≃ (U → Bool) := {
                  toFun := fun x i => x.val i
                  invFun := fun v => ⟨restore v,correct _ (by intro i hi; simp [restore,hi]) (by
                    intro i hi; have out := Finset.disjoint_right.mp dis hi; simp [restore,out,hi])⟩
                  left_inv := by intro x; apply Subtype.ext; funext i
                                 have h := ((char _).1 x.property).2
                                 by_cases f : i ∈ F <;> by_cases g : i ∈ T <;> simp_all [restore]
                  right_inv := by intro v; funext i; have out := i.property
                                  simp [U] at out; simp [restore,out] }
                rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,
                  Fintype.card_coe,Finset.card_compl]
              next bad =>
                have empty : IsEmpty X := ⟨fun x => by
                  have ⟨f,g⟩ := ((char _).1 x.property).2; apply bad
                  exact Finset.disjoint_left.mpr (fun i hi hj => by
                    have := f i hi; have := g i hj; grind)⟩
                exact Nat.card_of_isEmpty

end PathLaw
