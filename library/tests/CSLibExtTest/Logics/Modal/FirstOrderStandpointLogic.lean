/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.FirstOrderStandpointLogic
import Mathlib.Data.Fin.VecNotation

namespace FirstOrderStandpointLogicTest

open Cslib.Logic.Standpoint Cslib.Logic.Standpoint.Formula

/-- A signature with one binary predicate, one constant and the standpoint symbols `true`
(the universal standpoint) and `false`. -/
def sig : Signature where
  Pred := Unit
  arity _ := 2
  Const := Unit
  Std := Bool
  univ := true

/-- The universal standpoint of this signature is `true`. -/
example : sig.univ = true := rfl

/-- The atom `P(c, x)` with the constant `c` and the variable `x = 0`. -/
example : Formula sig ℕ := pred () ![Term.const (), Term.var 0]

/-- The standpoint expression `(s ∩ *) ∖ s` for `s = false`. -/
example : StandpointExpr sig := .diff (.inter (.sym false) (.sym sig.univ)) (.sym false)

/-- `∀x.φ` is `∃^{=0}x.¬φ`. -/
example (φ : Formula sig ℕ) : all 0 φ = countEx .eq 0 0 (neg φ) := rfl

/-- `∃x.φ` is `∃^{≥1}x.φ`. -/
example (φ : Formula sig ℕ) : ex 0 φ = countEx .ge 1 0 φ := rfl

/-- `□ₑφ` is `¬◇ₑ¬φ`. -/
example (e : StandpointExpr sig) (φ : Formula sig ℕ) : box e φ = neg (dia e (neg φ)) := rfl

/-- `φ → ψ` unfolds to `¬(¬¬φ ∧ ¬ψ)`, through `φ → ψ = ¬φ ∨ ψ` and the standard disjunction. -/
example (φ ψ : Formula sig ℕ) : imp φ ψ = neg (and (neg (neg φ)) (neg ψ)) := rfl

/-- `φ ↔ ψ` is `(φ → ψ) ∧ (ψ → φ)`. -/
example (φ ψ : Formula sig ℕ) : iff φ ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- Distinct constructors give distinct formulae: a negation is not a conjunction. -/
example (φ : Formula sig ℕ) : neg φ ≠ and φ φ := by
  intro h
  cases h

/-- Counting quantifiers with different comparisons are different formulas. -/
example (φ : Formula sig ℕ) : countEx .le 1 0 φ ≠ countEx .ge 1 0 φ := by
  intro h
  cases h

/-- A formula mixing all the constructors: `∀x.(P(c, x) → □_* (x ≐ c ∨ ◇_{false} P(x, x)))`. -/
example : Formula sig ℕ :=
  all 0 (imp (pred () ![Term.const (), Term.var 0])
    (box (.sym sig.univ) (or (eq (.var 0) (.const ()))
      (dia (.sym false) (pred () ![Term.var 0, Term.var 0])))))

end FirstOrderStandpointLogicTest
