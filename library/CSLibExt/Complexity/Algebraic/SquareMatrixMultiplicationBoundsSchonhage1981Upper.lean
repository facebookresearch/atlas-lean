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

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsStrassen1987Upper

/-!
# Schönhage's 1981 bound on the square matrix multiplication exponent

`schonhage1981Upper` follows from Strassen's bound of `2.4785` over every field.
The inequality `110 ^ 5 ≤ 140600 ^ 2` puts `5 / 2` below the required logarithm ratio.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic

universe u v

/-- **Schönhage's 1981 bound on the matrix multiplication exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le \log_{110} 140600$.

Source: C15a [S1981], Schönhage's `log₁₁₀ 140600` bound. -/
public theorem schonhage1981Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal (Real.log 140600 / Real.log 110) := by
  intro F _
  refine (strassen1987Upper F).trans (ENNReal.ofReal_le_ofReal ?_)
  have hbase : 0 < Real.log 110 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hbase).2
  have hpowers := Real.log_le_log (by norm_num : (0 : ℝ) < 110 ^ 5)
    (by norm_num : (110 : ℝ) ^ 5 ≤ 140600 ^ 2)
  simp only [Real.log_pow, Nat.cast_ofNat] at hpowers
  linarith

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
