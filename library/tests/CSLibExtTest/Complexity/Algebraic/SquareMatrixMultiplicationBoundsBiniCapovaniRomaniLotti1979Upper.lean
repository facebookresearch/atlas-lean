/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsBiniCapovaniRomaniLotti1979Upper
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsBiniCapovaniRomaniLotti1979Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

/-- The bound over the rationals, a field of characteristic zero. -/
example : squareMatrixMultiplicationCircuitExponent ℚ ≤
    ENNReal.ofReal (3 * (Real.log 10 / Real.log 12)) :=
  biniCapovaniRomaniLotti1979Upper ℚ

/-- The bound over the two-element field, a finite field. -/
example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal (3 * (Real.log 10 / Real.log 12)) :=
  biniCapovaniRomaniLotti1979Upper (ZMod 2)

/-- The bound is strictly below the naive exponent `3`, over every field. -/
example (F : Type) [Field F] : squareMatrixMultiplicationCircuitExponent F < 3 := by
  refine (biniCapovaniRomaniLotti1979Upper F).trans_lt ?_
  have h12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hlt : Real.log 10 < Real.log 12 := Real.log_lt_log (by norm_num) (by norm_num)
  have hfrac : Real.log 10 / Real.log 12 < 1 := (div_lt_one h12).mpr hlt
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)

/-- Together with the output-cost lower bound, the exponent of the three-element field lies
between `2` and `3 log₁₂ 10`. -/
example : 2 ≤ squareMatrixMultiplicationCircuitExponent (ZMod 3) ∧
    squareMatrixMultiplicationCircuitExponent (ZMod 3) ≤
      ENNReal.ofReal (3 * (Real.log 10 / Real.log 12)) :=
  ⟨two_le_squareMatrixMultiplicationCircuitExponent (ZMod 3),
    biniCapovaniRomaniLotti1979Upper (ZMod 3)⟩

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsBiniCapovaniRomaniLotti1979Upper
