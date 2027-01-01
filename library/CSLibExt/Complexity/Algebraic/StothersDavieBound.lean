/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent
import CSLibExt.Complexity.Algebraic.StothersDavieBound.Certificate

/-!
# Stothers–Davie bound on the square matrix-multiplication exponent

This module proves `stothersDavie2013Upper`: for every field $F$, the square matrix multiplication
exponent $\omega(F)$ of the arithmetic-circuit model is at most $2.373689703$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open LaserMethod

universe u

/-- **Stothers–Davie bound on the matrix multiplication exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.373689703$.

Source: C15a [S2010, DS2013], bound `2.373689703`. -/
theorem stothersDavie2013Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((2373689703 : ℝ) / 1000000000) := by
  intro F _
  by_contra bad
  obtain ⟨p, hp⟩ := nonempty_tensorValuation bad
  exact (p.log_seven_lt_v_cwTensor hp).not_ge p.v_cwTensor_le

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
