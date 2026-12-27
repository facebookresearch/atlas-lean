/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge

/-!
# Characteristic invariance of the square matrix multiplication exponent

`characteristicInvariance` specializes the rectangular result to aspect one.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic

universe u v

/-- **The square exponent depends only on the characteristic.** If two infinite fields $F$ and $K$
have the same characteristic, then the square matrix multiplication exponents of $F$ and $K$ in the
arithmetic-circuit model are equal.

Source: C15a additional comments and [S1981]: the exponent depends only on
the field characteristic. This circuit-model transfer is not proved. -/
public theorem characteristicInvariance :
    ∀ (F : Type u) (K : Type v) [Field F] [Field K] [Infinite F] [Infinite K],
      ringChar F = ringChar K →
      squareMatrixMultiplicationCircuitExponent F =
        squareMatrixMultiplicationCircuitExponent K
    := by
  intro F K _ _ _ _ h
  exact DualMatrixMultiplicationBoundsWanted.characteristicInvariance F K h 1 zero_le_one

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
