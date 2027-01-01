/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.PolynomialCalculusCircuitLowerBounds

open Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds MvPolynomial

variable {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))

-- The constant monomial is still counted with no input variables.
example (s ℓ : ℕ) : encodingParameter 0 s ℓ = s + 1 := by
  simp [encodingParameter, monomials]

-- There is no output-gate constraint, or any other circuit axiom, for size zero.
example : algCircuit (s := 0) (ℓ := ℓ) f = ∅ := by
  ext p
  simp [algCircuit]

-- The constant leaf contributes its scalar to the degree-zero coefficient.
example (a : ZMod 2) : leafCoefficient (constantMonomial n ℓ) (.constant a) = a := by
  have h : exponent (constantMonomial n ℓ) = 0 := by
    ext; simp [exponent, constantMonomial]
  simp [leafCoefficient, circuitPolynomial, Cslib.Complexity.Algebraic.ArithmeticCircuit.evaluate,
    polynomialOperand, Cslib.Complexity.Algebraic.ArithmeticOperand.evaluate, h]

-- PCR allows the complementarity axiom as the first line, but not an empty refutation.
example (x : EncodingVariable n s ℓ) : pcrStep f [] (X (x, false) + X (x, true) - 1) :=
  Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))

example : ¬ pcrRefutation f ([] : List (PCRPolynomial n s ℓ)) := by
  simp [pcrRefutation]
