/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1981Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Pan's 1981 bound on the matrix multiplication exponent
-/

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1981Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((25161 : ℝ) / 10000) :=
  pan1981Upper ℚ

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((25161 : ℝ) / 10000) :=
  pan1981Upper (ZMod 2)

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1981Upper
