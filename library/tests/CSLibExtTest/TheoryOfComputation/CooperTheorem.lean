/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.CooperTheorem

/-!
# Tests for Cooper's theorem

Formulas in `x` alone (no other variables):

* `1 ≤ x ∧ x ≤ 0` has no integer solution: its formula at minus infinity is false, `δ = 1`,
  and its only lower bound `1` fails.
* `x ≤ 5 ∧ 2 ∣ 1 + x` has no lower bound; its formula at minus infinity holds at `1 < δ = 2`.
* `1 ≤ 2 * x` normalizes to `1 ≤ x ∧ 2 ∣ x`, which is normalized and has positive divisors.
* Positive divisors are needed: `0 ∣ x` holds at `x = 0`, but it has `δ = 0` and no lower bound,
  so the right-hand side of the second statement is false.
-/

namespace CSLibExtTest.TheoryOfComputation.CooperTheorem

open Cslib.Logic.CooperWanted

-- The zero linear form in no other variables.
abbrev z : Fin 0 → ℤ := fun _ => 0

-- `1 ≤ x ∧ 0 ≤ -x`, that is, `1 ≤ x ∧ x ≤ 0`.
abbrev φ₁ : CooperFormula 0 := .conj (.lit (.le 1 1 z)) (.lit (.le 0 (-1) z))

example : ¬ ∃ x : ℤ, φ₁.eval z x := by
  rw [(cooper_theorem .tru z trivial).2 φ₁ z
    (by simp [CooperFormula.normalized, CooperLiteral.coeff])
    (by simp [CooperFormula.divisorsPos])]
  simp [CooperFormula.minusInf, CooperFormula.eval, CooperLiteral.eval, CooperFormula.delta,
    CooperFormula.divisors, CooperFormula.lowerBounds, CooperFormula.lowerBoundsList]

-- `-5 ≤ -x ∧ 2 ∣ 1 + x`, that is, `x ≤ 5 ∧ 2 ∣ 1 + x`.
abbrev φ₂ : CooperFormula 0 := .conj (.lit (.le (-5) (-1) z)) (.lit (.dvd 2 1 1 z))

example : φ₂.delta = 2 ∧ φ₂.lowerBounds z = ∅ := by
  simp [CooperFormula.delta, CooperFormula.divisors, CooperFormula.lowerBounds,
    CooperFormula.lowerBoundsList]

example : ∃ x : ℤ, φ₂.eval z x := by
  rw [(cooper_theorem .tru z trivial).2 φ₂ z
    (by simp [CooperFormula.normalized, CooperLiteral.coeff])
    (by simp [CooperFormula.divisorsPos])]
  refine .inl ⟨1, by simp [CooperFormula.delta, CooperFormula.divisors], ?_⟩
  simp [CooperFormula.minusInf, CooperFormula.eval, CooperLiteral.eval]

-- `1 ≤ 2 * x`.
abbrev φ₃ : CooperFormula 0 := .lit (.le 1 2 z)

example : φ₃.normalize = .conj (.lit (.le 1 1 z)) (.lit (.dvd 2 0 1 fun _ => 0)) := by
  simp [CooperFormula.normalize, CooperFormula.mapLiterals, CooperFormula.mult,
    CooperFormula.xCoeffAbs, CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff,
    CooperLiteral.scale, CooperLiteral.substMult]

example : φ₃.normalize.normalized ∧ φ₃.normalize.divisorsPos ∧
    ((∃ x : ℤ, φ₃.eval z x) ↔ ∃ x : ℤ, φ₃.normalize.eval z x) :=
  (cooper_theorem φ₃ z trivial).1

-- `0 ∣ 0 + 1 * x`, with the divisor `0` that positive divisors exclude.
abbrev φ₄ : CooperFormula 0 := .lit (.dvd 0 0 1 z)

example : (∃ x : ℤ, φ₄.eval z x) ∧ φ₄.delta = 0 ∧ φ₄.lowerBounds z = ∅ := by
  refine ⟨⟨0, by simp [CooperFormula.eval, CooperLiteral.eval]⟩, ?_, ?_⟩
  · simp [CooperFormula.delta, CooperFormula.divisors]
  · simp [CooperFormula.lowerBounds, CooperFormula.lowerBoundsList]

example : ¬ ((∃ j ∈ Finset.range φ₄.delta, φ₄.minusInf.eval z ↑j) ∨
    ∃ l ∈ φ₄.lowerBounds z, ∃ j ∈ Finset.range φ₄.delta, φ₄.eval z (l + ↑j)) := by
  simp [CooperFormula.delta, CooperFormula.divisors]

end CSLibExtTest.TheoryOfComputation.CooperTheorem
