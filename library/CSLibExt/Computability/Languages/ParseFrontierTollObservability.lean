/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Observable tolls at stopping frontiers of a binary parse -/

@[expose] public section
namespace FrontierToll

open TreeFrontier (Shape cuts)

private theorem fork_mem_cuts {l r x y : Shape} :
    Shape.fork x y ∈ cuts (.fork l r) ↔ x ∈ cuts l ∧ y ∈ cuts r := by
  simp [cuts, Finset.mem_image, Prod.exists]

/-- **A bill charges only the tip addresses of the selected frontier.**
Addresses are lists with the most recent turn first, so descending prepends one bit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered children. The stopping bill is local. Defined here. -/
def bill (w : List Bool → Int) (a : List Bool) : Shape → Int
  | .leaf => w a | .fork l r => bill w (false::a) l+bill w (true::a) r

/-- **Each fork defect measures the charge change from expanding a single stopped fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary shapes. The local charge difference is defined here. Defined here. -/
def defect (w : List Bool → Int) (a : List Bool) := w (false::a)+w (true::a)-w a

/-- **Two defect tables agree on every fork reached inside the supplied tree.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
recursive tree structure. The internal comparison is local. Defined here. -/
def Agree (d e : List Bool → Int) (a : List Bool) : Shape → Prop
  | .leaf => True | .fork l r => d a=e a ∧ Agree d e (false::a) l ∧ Agree d e (true::a) r

private def gen (z : Int) (d left : List Bool → Int) : List Bool → Int
  | [] => z | false::a => left a | true::a => gen z d left a+d a-left a

/-- **All frontier readings identify the root charge and precisely the internal fork defects.**
Every prescription of these quantities is feasible. Even fixing the charge of each
left child arbitrarily still permits one realization: the right-child charge is
forced by that choice and the parent's charge and defect. The root and left-child
choices uniquely determine the extended toll table for fixed defects everywhere.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
parse shapes. The identification and freedom theorem are local. Proved here. -/
theorem observe (t : Shape) (v w : List Bool → Int) :
    ((∀ f ∈ cuts t, bill v [] f=bill w [] f) ↔ v []=w [] ∧ Agree (defect v) (defect w) [] t) ∧
      ∀ (z : Int) (d left : List Bool → Int),∃! u : List Bool → Int,
        u []=z ∧ (∀ a,defect u a=d a) ∧ ∀ a,u (false::a)=left a := by
  have stop (s : Shape) : Shape.leaf ∈ cuts s := by cases s <;> simp [cuts]
  have kernel (s : Shape) (a : List Bool) :
      (∀ f ∈ cuts s, bill v a f-bill w a f=v a-w a) ↔ Agree (defect v) (defect w) a s := by
    induction s generalizing a with
    | leaf =>
      constructor
      · exact fun _ => trivial
      · intro _ f ok
        cases f with
        | leaf => rfl
        | fork _ _ => simp [cuts] at ok
    | fork l r il ir =>
      constructor
      · intro h
        have root := h (.fork .leaf .leaf) (fork_mem_cuts.mpr ⟨stop _, stop _⟩)
        dsimp only [bill] at root
        refine ⟨by dsimp [defect]; omega,(il _).1 ?_,(ir _).1 ?_⟩
        · intro g ok
          have b := h (.fork g .leaf) (fork_mem_cuts.mpr ⟨ok, stop _⟩)
          dsimp only [bill] at b; omega
        · intro g ok
          have b := h (.fork .leaf g) (fork_mem_cuts.mpr ⟨stop _, ok⟩)
          dsimp only [bill] at b; omega
      · rintro ⟨eq,el,er⟩ g ok; cases g with
        | leaf => rfl
        | fork x y =>
          obtain ⟨hx, hy⟩ := fork_mem_cuts.mp ok
          have ll := (il _).2 el x hx; have rr := (ir _).2 er y hy
          dsimp only [defect] at eq; dsimp only [bill]; omega
  constructor
  · constructor
    · intro h; have root := h .leaf (stop _)
      change v []=w [] at root; exact ⟨root,(kernel t []).1 (fun f ok => by rw [h f ok,root]; simp)⟩
    · rintro ⟨root,eq⟩ f ok; have h := (kernel t []).2 eq f ok; omega
  · intro z d left
    let u := gen z d left
    refine ⟨u,⟨rfl,fun a => by dsimp [defect,u,gen]; ring,fun _ => rfl⟩,?_⟩
    rintro g ⟨root,eq,l⟩; funext a; induction a with
    | nil => exact root
    | cons b s ih => cases b with
      | false => exact l s
      | true => have e := eq s; dsimp [defect] at e; change _=u s+d s-left s; rw [l,ih] at e; omega

end FrontierToll
