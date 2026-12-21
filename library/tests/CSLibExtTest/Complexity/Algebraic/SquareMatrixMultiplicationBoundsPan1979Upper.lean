/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1979Upper
import Mathlib.Algebra.Field.ZMod

/-! Tests for Pan's square matrix multiplication exponent bound. -/

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal (3 * (Real.log 196 / Real.log 436)) :=
  pan1979Upper (ZMod 2)

example : squareMatrixMultiplicationCircuitExponent ℚ < 3 := by
  refine (pan1979Upper ℚ).trans_lt ?_
  have hlog : Real.log 196 < Real.log 436 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log 436 := Real.log_pos (by norm_num)
  have hlt : 3 * (Real.log 196 / Real.log 436) < 3 := by
    linarith [(div_lt_one hpos).mpr hlog]
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).mpr hlt
