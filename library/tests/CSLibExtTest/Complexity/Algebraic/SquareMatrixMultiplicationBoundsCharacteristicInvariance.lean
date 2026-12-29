/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCharacteristicInvariance
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCharacteristicInvariance

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent ℚ =
    squareMatrixMultiplicationCircuitExponent ℝ :=
  characteristicInvariance ℚ ℝ (by simp)

-- Every infinite extension of the binary field has the exponent of its algebraic closure.
example (K : Type*) [Field K] [Infinite K] [Algebra (ZMod 2) K] :
    squareMatrixMultiplicationCircuitExponent K =
      squareMatrixMultiplicationCircuitExponent (AlgebraicClosure (ZMod 2)) := by
  apply characteristicInvariance
  rw [← Algebra.ringChar_eq (ZMod 2) K,
    ← Algebra.ringChar_eq (ZMod 2) (AlgebraicClosure (ZMod 2))]

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCharacteristicInvariance
