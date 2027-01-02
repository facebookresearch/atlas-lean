/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RecursiveProcedureSafety

/-! # Tests for inductive safety certificates of recursive procedures -/

open FirstOrder FirstOrder.Language Cslib.RecursiveProcedure

universe u v

variable {S : Language.{u, v}} (T : S.Theory)

-- A nullary procedure that only calls itself admits the false summary, even for false safety.
example : IsSafetyCertificate T (0 : Fin 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ .call 0 Fin.elim0) ⊥ (fun _ ↦ ⊥) :=
  ⟨.refl _, fun _ ↦ .refl _⟩

-- A closed summary can be inductive without implying the safety property.
example (M : Theory.ModelType.{u, v, max u v} T) :
    ¬ IsSafetyCertificate T (0 : Fin 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ .test ⊤ .top) ⊥ (fun _ ↦ ⊤) := by
  intro h
  exact h.1 M Fin.elim0 Fin.elim0 (BoundedFormula.realize_top.mpr trivial)

-- Even an uncalled procedure must satisfy its own inductiveness obligation.
example (M : Theory.ModelType.{u, v, max u v} T) :
    ¬ IsSafetyCertificate T (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ .test ⊤ .top) ⊤ (fun p ↦ if p = 0 then ⊤ else ⊥) := by
  intro h
  exact h.2 1 M (Sum.elim Fin.elim0 Fin.elim0) Fin.elim0 (BoundedFormula.realize_top.mpr trivial)

-- A unary call passes a local variable under a quantifier without capturing it.
example (S : Language) (x : Fin 0 ⊕ Fin 1) :
    let π : (p : Fin 2) → S.Formula (Fin p.val) :=
      Fin.cases ⊤ (fun p ↦ ∀' (Term.var (.inl (0 : Fin (p.val + 1))) =' Term.var (.inr 0)))
    Body.expand (arity := Fin.val) π
      (.disj (.test ⊥ .falsum) (.conj (.call 0 Fin.elim0) (.call 1 (fun _ ↦ .var x)))) =
      ⊥ ⊔ (⊤ ⊓ ∀' (Term.var (.inl x) =' Term.var (.inr 0))) := rfl
