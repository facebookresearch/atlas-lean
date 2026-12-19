/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.PositiveHornFiniteEntailment

/-!
# A finite serial graph without loops

Apply the finite countermodel theorem to the strict order on the natural numbers.
-/

open FirstOrder FirstOrder.Language
open MathlibExt.ModelTheory.PositiveHornFiniteEntailmentOpenGardenProblem37863Wanted

private inductive Edge : ℕ → Type
  | rel : Edge 2

private def graph : Language := ⟨fun _ => Empty, Edge⟩

private instance : graph.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

private def serialAtom : graph.BoundedFormula Empty 2 :=
  .rel Edge.rel (fun i => .var (.inr i))

private def loopAtom : graph.BoundedFormula Empty 1 :=
  .rel Edge.rel (fun _ => .var (.inr 0))

private instance : graph.Structure ℕ where
  funMap f := isEmptyElim f
  RelMap := fun {n} (r : Edge n) => match r with | .rel => fun xs => xs 0 < xs 1

example : ∃ (A : Type) (_ : graph.Structure A),
    Finite A ∧ Nonempty A ∧ A ⊨ serialAtom.ex.all ∧ ¬ A ⊨ loopAtom.ex := by
  apply positiveHornFiniteModelProperty_holds graph _ _
    (.all (.ex (.rel _ _))) (.ex (.rel _ _))
  refine ⟨ℕ, inferInstance, inferInstance, ?_, ?_⟩
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex]
    exact fun x => ⟨x + 1, Nat.lt_succ_self x⟩
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact fun ⟨x, hx⟩ => (Nat.lt_irrefl x) hx
