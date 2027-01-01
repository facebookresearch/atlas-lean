/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent
import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsDuanWuZhou2022Upper

/-!
# Zhdanovich's 2012 bound on the matrix multiplication exponent

Over every field the square matrix multiplication exponent in the arithmetic-circuit model
is at most `2.373`. This follows from the stronger Duan–Wu–Zhou bound `2.371866`
(`duanWuZhou2022Upper`). Zhdanovich's own argument is not formalized here.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

universe u

/-- **Zhdanovich's 2012 bound on the matrix multiplication exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.373$.

Source: C15a [Z2012], Zhdanovich bound `2.373`. -/
public theorem zhdanovich2012Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((2373 : ℝ) / 1000) := by
  intro F _
  exact (duanWuZhou2022Upper F).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
