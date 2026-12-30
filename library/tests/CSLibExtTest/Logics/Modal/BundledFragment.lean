/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BundledFragment
import Mathlib.Data.Fin.VecNotation

/-! # Tests for the bundled fragment of first-order modal logic -/

namespace CSLibExtTest.Logics.Modal.BundledFragment

open Cslib.Modal.Quantified BundledFormula

/-- The unary atomic formula `P(x)`. -/
private def P (x : ℕ) : BundledFormula := .atom 0 ![x]

/-- The binary atomic formula `R(x, y)`. -/
private def R (x y : ℕ) : BundledFormula := .atom 0 ![x, y]

-- A bundle removes only the variable it binds.
example : (exBox 0 (R 0 1)).freeVars = {1} ∧ (allBox 1 (R 0 1)).freeVars = {0} := by decide

-- An occurrence outside the scope of the bundle stays free.
example : (conj (P 0) (allBox 0 (P 0))).freeVars = {0} := by decide

-- The first formula binds two distinct variables. In the second, the inner `0` shadows the outer
-- `0`, which leaves `1` free.
example : (allBox 1 (exBox 0 (R 0 1))).IsSentence ∧ ¬ (allBox 0 (exBox 0 (R 0 1))).IsSentence := by
  unfold IsSentence
  decide

-- The dual bundles bind their variable too.
example (x : ℕ) (φ : BundledFormula) :
    (allDia x φ).freeVars = φ.freeVars.erase x ∧ (exDia x φ).freeVars = φ.freeVars.erase x :=
  ⟨rfl, rfl⟩

-- The propositional abbreviations have the expected free variables.
example (φ ψ : BundledFormula) : (⊥ : BundledFormula).IsSentence ∧ (⊤ : BundledFormula).IsSentence ∧
    (φ ⊔ ψ).freeVars = φ.freeVars ∪ ψ.freeVars ∧ (φ ⇨ ψ).freeVars = φ.freeVars ∪ ψ.freeVars :=
  ⟨by unfold IsSentence; decide, by unfold IsSentence; decide, rfl, rfl⟩

-- In the full language, `∀x₁□∃x₀□R(x₀, x₁)` has the newest variable in slot `0`.
example (c : (allBox 1 (exBox 0 (R 0 1))).freeVars → Fin 0) :
    (allBox 1 (exBox 0 (R 0 1))).toQuantified c =
      .all (.box (.ex (.box (.atom 0 ![0, 1])))) := by
  simp only [R, toQuantified]
  congr
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

-- With shadowing, `∀x₀□∃x₀□P(x₀)` refers to the inner variable.
example (c : (allBox 0 (exBox 0 (P 0))).freeVars → Fin 0) :
    (allBox 0 (exBox 0 (P 0))).toQuantified c = .all (.box (.ex (.box (.atom 0 ![0])))) := by
  simp only [P, toQuantified]
  congr
  funext i
  revert i
  rw [Fin.forall_fin_one]
  rfl

end CSLibExtTest.Logics.Modal.BundledFragment
