/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.PolynomialIdentityTestingLanguages

/-! # Tests for polynomial identity testing over the integers on bitstrings -/

namespace CSLibExtTest.Complexity.Algebraic.PolynomialIdentityTestingLanguages

open Cslib.Circuits Cslib.Complexity.Algebraic.PolynomialIdentityTesting
open MetaMathlibExt.BitstringEncoding

/-- The empty list of division-free integer gates in the variable `x`. -/
private abbrev start : Program (signature ℤ (Fin 1)) 0 0 := .empty

/-- `x - x` reading one input gate twice. -/
private def shared : DivisionFreeCircuit ℤ (Fin 1) where
  program := (start.gate ⟨.var 0, fun i => i.elim0⟩).gate ⟨.sub, ![.gate 0, .gate 0]⟩
  outputs _ := .gate 1

/-- `-2 * x`, a formula. -/
private def scaled : DivisionFreeCircuit ℤ (Fin 1) where
  program := (start.gate ⟨.var 0, fun i => i.elim0⟩).gate ⟨.scale (-2), ![.gate 0]⟩
  outputs _ := .gate 1

example : gateRecords scaled.program = [(0, (false, 0), 0, 0), (5, (true, 2), 0, 0)] := by
  decide +kernel

example : acitDecision (circuitCode shared) = true := by
  rw [acitDecision_circuitCode]
  change MvPolynomial.X 0 - MvPolynomial.X 0 = _
  exact sub_self _

/-- The shared circuit is a yes-instance of ACIT but no instance of AFIT. -/
example : afitDecision (circuitCode shared) = false := by
  rw [← Bool.not_eq_true, afitDecision_circuitCode]
  rintro ⟨h, -⟩
  exact absurd (h (0 : Fin 2)) (by decide +kernel)

example : acitDecision (circuitCode scaled) = false := by
  rw [← Bool.not_eq_true, acitDecision_circuitCode]
  change ¬ MvPolynomial.C (-2) * MvPolynomial.X 0 = _
  simp

/-- The empty bitstring describes no circuit. -/
example : acitDecision [] = false := by
  rw [← Bool.not_eq_true]
  simp only [acitDecision, decide_eq_true_eq]
  rintro ⟨n, c, hc, -⟩
  have h := congrArg (bitDecode (α := ℕ × List (ℕ × (Bool × ℕ) × ℕ × ℕ) × ℕ)) hc
  rw [circuitCode, bitDecode_bitEncode] at h
  cases h

/-- Equal rows give a yes-instance of SDIT, and the determinant of the empty matrix is `1`. -/
example : sditDecision (matrixCode !![.inr 0, .inl 3; .inr 0, .inl 3]) = true ∧
    sditDecision (matrixCode (n := 0) !![]) = false := by
  constructor
  · rw [sditDecision_matrixCode]
    simp [SDIT, symbolicMatrix, Matrix.det_fin_two, mul_comm]
  · rw [← Bool.not_eq_true, sditDecision_matrixCode]
    simp [SDIT]

end CSLibExtTest.Complexity.Algebraic.PolynomialIdentityTestingLanguages
