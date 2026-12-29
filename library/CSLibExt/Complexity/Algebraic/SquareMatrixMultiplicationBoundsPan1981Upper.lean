/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsStrassen1987Upper

/-!
# Pan's 1981 bound on the matrix multiplication exponent

Over every field the square matrix multiplication exponent in the arithmetic-circuit model
is at most `2.5161`, by Strassen's 1987 bound.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

universe u

/-- **Pan's 1981 bound on the matrix multiplication exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.5161$.

Source: C15a [P1981], Pan's decimal bound `2.5161`. -/
public theorem pan1981Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((25161 : ℝ) / 10000) := by
  intro F _
  exact (strassen1987Upper F).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
