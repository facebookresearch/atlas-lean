/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RankOneAxiom
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for rank-one modal axioms

With one unary operator `□`, the distribution axiom `□(p₀ → p₁) → (□p₀ → □p₁)`, with `φ → ψ`
written as `¬(φ ∧ ¬ψ)`, and the axiom `¬□⊥` are rank-one axioms. With operators of arities zero,
one and two, `L₂(p₀, ⊤) ∧ ¬L₀` is a rank-one axiom, and a nullary operator takes no argument.
-/

namespace CSLibExtTest.Logics.Modal.RankOneAxiom

open Cslib.Modal.Coalgebraic

/-- The signature with one unary operator, the box. -/
private def boxSignature : ModalSignature where
  Op := Unit
  arity _ := 1

/-- The implication `φ → ψ`, written with the primitives as `¬(φ ∧ ¬ψ)`. -/
private def imp {S : Type} (φ ψ : PropFormula S) : PropFormula S :=
  .neg (.and φ (.neg ψ))

/-- The box applied to a propositional formula over the variables `ℕ`. -/
private def box (φ : PropFormula ℕ) : PropFormula (ModalAtom boxSignature (PropFormula ℕ)) :=
  .atom ⟨(), fun _ => φ⟩

/-- The distribution axiom `□(p₀ → p₁) → (□p₀ → □p₁)` is a rank-one axiom. -/
example : RankOneAxiom boxSignature ℕ :=
  imp (box (imp (.atom 0) (.atom 1))) (imp (box (.atom 0)) (box (.atom 1)))

/-- The axiom `¬□⊥` is a rank-one axiom: its one modal argument, `⊥`, is propositional. -/
example : RankOneAxiom boxSignature ℕ :=
  PropFormula.neg (box .bot)

/-- The signature with one operator of each arity zero, one and two. -/
private def mixedSignature : ModalSignature where
  Op := Fin 3
  arity i := i

/-- The binary operator `L₂` applied to two propositional formulas. -/
private def binary (φ ψ : PropFormula ℕ) :
    PropFormula (ModalAtom mixedSignature (PropFormula ℕ)) :=
  .atom ⟨(2 : Fin 3), ![φ, ψ]⟩

/-- The nullary operator `L₀`. -/
private def nullary : PropFormula (ModalAtom mixedSignature (PropFormula ℕ)) :=
  .atom ⟨(0 : Fin 3), ![]⟩

/-- `L₂(p₀, ⊤) ∧ ¬L₀` is a rank-one axiom. -/
example : RankOneAxiom mixedSignature ℕ :=
  PropFormula.and (binary (.atom 0) .top) (PropFormula.neg nullary)

/-- The nullary operator takes no argument, so it forms one expression only. -/
example (f g : Fin (mixedSignature.arity (0 : Fin 3)) → PropFormula ℕ) :
    (⟨(0 : Fin 3), f⟩ : ModalAtom mixedSignature (PropFormula ℕ)) = ⟨(0 : Fin 3), g⟩ := by
  rw [show f = g from funext fun i => i.elim0]

/-- Truth is the negation of falsity. -/
example : (PropFormula.top : PropFormula ℕ) = .neg .bot :=
  rfl

end CSLibExtTest.Logics.Modal.RankOneAxiom
