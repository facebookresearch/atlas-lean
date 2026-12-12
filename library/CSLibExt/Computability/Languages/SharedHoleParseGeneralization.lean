/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Sum.Basic
import Mathlib.Tactic

/-! # The shared-hole generalization of two ordered parse trees -/

@[expose] public section
namespace CommonParse

/-- **An ordered full parse tree has labeled tips and binary forks.**
In a pattern the tip labels distinguish terminal constants from substitution holes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parse trees. Patterns use `FreeMagma`. -/
abbrev Tree (X : Type*) := FreeMagma X

abbrev Tree.tip {X : Type*} : X → Tree X := FreeMagma.of

/-- **Replacing tip labels by trees performs simultaneous substitution.**
A repeated label gets the same replacement tree wherever it occurs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
labeled terminals. Substitution uses `FreeMagma.lift`. -/
def plug {X Y : Type*} (f : X → Tree Y) : Tree X → Tree Y :=
  FreeMagma.lift f

/-- **The common pattern keeps equal terminals and aligned forks, naming other pairs as holes.**
The pair is ordered; its first and second components are the two ground substitutions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse shapes. The disagreement pattern is local. Defined here. -/
def common : Tree Nat → Tree Nat → Tree (Nat ⊕ (Tree Nat × Tree Nat))
  | .of a,.of b => if a=b then .of (.inl a) else .of (.inr (.of a,.of b))
  | .mul l r,.mul x y => .mul (common l x) (common r y)
  | .of a,.mul x y => .of (.inr (.of a,.mul x y))
  | .mul l r,.of b => .of (.inr (.mul l r,.of b))

/-- **A tip label occurs when it appears in either branch or is the root tip itself.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
labeled tips. The occurrence test is local. Defined here. -/
def occurs {X : Type*} (x : X) : Tree X → Prop
  | .of y => x=y | .mul l r => occurs x l ∨ occurs x r

/-- **Every joint pattern specializes to the common pattern, uniquely on its occurring holes.**
Projecting each disagreement pair reconstructs the two input trees. For any other
pattern producing both inputs, replace each hole by the common pattern of its two
assigned trees. This single replacement works at all occurrences. Any replacement
producing that same common pattern agrees with it at every used hole, without a
claim on unused names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
parse trees; shared substitution and the factorization are local. Proved here. -/
theorem universal {V : Type*} (u v : Tree Nat) (P : Tree (Nat ⊕ V)) (s t : V → Tree Nat) :
    let assign := fun (f : V → Tree Nat) => Sum.elim Tree.tip f
    let mapHole := fun (f : V → Tree (Nat ⊕ (Tree Nat × Tree Nat))) =>
      Sum.elim (fun a : Nat => Tree.tip (.inl a)) f
    (plug (Sum.elim Tree.tip Prod.fst) (common u v)=u ∧
      plug (Sum.elim Tree.tip Prod.snd) (common u v)=v) ∧
      (plug (assign s) P=u → plug (assign t) P=v →
        let g := fun z => common (s z) (t z)
        plug (mapHole g) P=common u v ∧ ∀ f,plug (mapHole f) P=common u v →
          ∀ z,occurs (.inr z) P → f z=g z) := by
  intro assign mapHole
  have ground (a b : Tree Nat) : plug (Sum.elim Tree.tip Prod.fst) (common a b)=a ∧
      plug (Sum.elim Tree.tip Prod.snd) (common a b)=b := by
    induction a using FreeMagma.rec generalizing b with
    | of a => cases b with
      | of b => by_cases eq : a=b <;> simp [common,eq,plug,Tree.tip]
      | mul x y => exact ⟨rfl,rfl⟩
    | mul l r il ir => cases b with
      | of b => exact ⟨rfl,rfl⟩
      | mul x y =>
        obtain ⟨a,b⟩ := il x
        obtain ⟨c,d⟩ := ir y
        exact ⟨congrArg₂ FreeMagma.mul a c, congrArg₂ FreeMagma.mul b d⟩
  refine ⟨ground u v,?_⟩; rintro rfl rfl
  let g := fun z => common (s z) (t z)
  have factor (p : Tree (Nat ⊕ V)) :
      plug (mapHole g) p=common (plug (assign s) p) (plug (assign t) p) := by
    induction p using FreeMagma.rec with
    | of x => cases x <;> simp [common,plug,mapHole,assign,g,Tree.tip]
    | mul l r hl hr =>
      change FreeMagma.mul (plug (mapHole g) l) (plug (mapHole g) r) = _
      rw [hl, hr]
      rfl
  refine ⟨factor P,?_⟩; intro f h z m; rw [←factor] at h
  induction P using FreeMagma.rec with
  | of x => obtain rfl := m; exact h
  | mul l r hl hr =>
    change FreeMagma.mul _ _ = FreeMagma.mul _ _ at h
    injection h with el er
    rcases m with m|m
    · exact hl el m
    · exact hr er m

end CommonParse
