/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
import Mathlib.Tactic

/-! # Separating substitution suites for ordered binary templates -/

@[expose] public section
namespace TermProbes
open Finset

/- **An unlabelled test result has constant leaves and ordered binary forks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parse shapes. We use `TreeFrontier.Shape`. -/
open TreeFrontier (Shape)

/-- **A template can also place a named variable at any leaf.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary trees. The substitution templates are local. Defined here. -/
inductive Term (I : Type*) where | leaf | var (i : I) | fork (l r : Term I)

/-- **A probe substitutes a leaf or a two-leaf cherry for each variable.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered children. The probe evaluation is local. Defined here. -/
def run {I : Type*} (test : I → Bool) : Term I → Shape
  | .leaf => .leaf | .var i => if test i then .fork .leaf .leaf else .leaf
  | .fork l r => .fork (run test l) (run test r)

/-- **A suite separates all templates exactly when its variable codes are distinct and mixed.**
Assume at least one test. The all-leaf and all-cherry patterns are reserved by
constant templates. All remaining bit patterns can be assigned freely to variable
names. There are no additional constraints from terms with deeper nesting.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parses. The separating-suite criterion is local. Proved here. -/
theorem suite {I : Type*} [Fintype I] (k : Nat) (pos : 0 < k) :
    let valid := fun (c : I → Fin k → Bool) => Function.Injective
      (fun t : Term I => fun j => run (fun i => c i j) t)
    (∀ c,valid c ↔ Function.Injective c ∧ ∀ i,(∃ j,c i j=false) ∧ ∃ j,c i j=true) ∧
      ((∃ c,valid c) ↔ Fintype.card I≤2^k-2) := by
  classical
  intro valid; let first : Fin k := ⟨0,pos⟩
  have crit c : valid c ↔ Function.Injective c ∧ ∀ i,(∃ j,c i j=false) ∧ ∃ j,c i j=true := by
    constructor
    · intro v; constructor
      · intro a b h; have eq : (Term.var a : Term I)=.var b := v (by simp [run,h])
        exact Term.var.inj eq
      · intro i; constructor
        · by_contra! no
          have e : (Term.var i : Term I)=.fork .leaf .leaf := v (by funext j; simp [run,no])
          contradiction
        · by_contra! no; have e : (Term.var i : Term I)=.leaf := v (by funext j; simp [run,no])
          contradiction
    · rintro ⟨inj,mix⟩ a b eq
      have atJ j := congrFun eq j
      induction a generalizing b with
      | leaf => cases b with
        | leaf => rfl
        | var i => obtain ⟨j,m⟩ := (mix i).2; have e := atJ j; simp [run,m] at e
        | fork l r => have e := atJ first; simp [run] at e
      | var i => cases b with
        | leaf => obtain ⟨j,m⟩ := (mix i).2; have e := atJ j; simp [run,m] at e
        | var h => congr 1; apply inj; funext j; have e := atJ j
                   cases m : c i j <;> cases t : c h j <;> simp_all [run]
        | fork l r => obtain ⟨j,m⟩ := (mix i).1; have e := atJ j; simp [run,m] at e
      | fork l r il ir => cases b with
        | leaf => have e := atJ first; simp [run] at e
        | var i => obtain ⟨j,m⟩ := (mix i).1; have e := atJ j; simp [run,m] at e
        | fork a b =>
          have parts j := TreeFrontier.Shape.fork.inj (atJ j)
          exact congrArg₂ Term.fork (il (funext (fun j => (parts j).1)) (fun j => (parts j).1))
            (ir (funext (fun j => (parts j).2)) (fun j => (parts j).2))
  let a : Fin k → Bool := fun _ => false; let b : Fin k → Bool := fun _ => true
  let S := ((univ : Finset (Fin k → Bool)).erase a).erase b
  have ab : b≠a := fun h => Bool.noConfusion (congrFun h first)
  have card : S.card=2^k-2 := by dsimp [S]; rw [card_erase_of_mem (by simp [ab]),
      card_erase_of_mem (mem_univ _)]; simp; omega
  have mem (v : Fin k → Bool) : v ∈ S ↔ (∃ j,v j=false) ∧ ∃ j,v j=true := by
    simp only [S,mem_erase,mem_univ,and_true]; constructor
    · rintro ⟨nb,na⟩; constructor
      · by_contra! no; exact nb (funext (fun j => by simpa [b] using no j))
      · by_contra! no; exact na (funext (fun j => by simpa [a] using no j))
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; exact ⟨fun e => by rw [e] at hi; contradiction,
        fun e => by rw [e] at hj; contradiction⟩
  refine ⟨crit,?_⟩; rw [←card]; constructor
  · rintro ⟨c,ok⟩; obtain ⟨inj,m⟩ := (crit c).1 ok
    let e : I ↪ ↥S := ⟨fun i => ⟨c i,(mem _).2 (m i)⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩
    simpa using Fintype.card_le_of_embedding e
  · intro bound; have em : Nonempty (I ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa)
    obtain ⟨e⟩ := em; exact ⟨fun i => (e i).val,(crit _).2
      ⟨Subtype.val_injective.comp e.injective,fun i => (mem _).1 (e i).2⟩⟩

end TermProbes
