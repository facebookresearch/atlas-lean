/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsStrassen1987Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Strassen's 1987 bound on the matrix multiplication exponent
-/

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsStrassen1987Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

/-- The bound over the rationals, a field of characteristic zero. -/
example : squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((24785 : ℝ) / 10000) :=
  strassen1987Upper ℚ

/-- The bound over every prime field `ZMod p`. -/
example (p : ℕ) [Fact p.Prime] : squareMatrixMultiplicationCircuitExponent (ZMod p) ≤
    ENNReal.ofReal ((24785 : ℝ) / 10000) :=
  strassen1987Upper (ZMod p)

/-- The bound over the finite field with two elements. -/
example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((24785 : ℝ) / 10000) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  strassen1987Upper (ZMod 2)

/-- The bound improves on Strassen's 1969 bound: the exponent over `ℚ` is below `2.5`. -/
example : squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal (5 / 2) :=
  (strassen1987Upper ℚ).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-- Together with the output-size lower bound, the exponent over `ℚ` lies in `[2, 2.4785]`. -/
example : 2 ≤ squareMatrixMultiplicationCircuitExponent ℚ ∧
    squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((24785 : ℝ) / 10000) :=
  ⟨two_le_squareMatrixMultiplicationCircuitExponent ℚ, strassen1987Upper ℚ⟩

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsStrassen1987Upper
