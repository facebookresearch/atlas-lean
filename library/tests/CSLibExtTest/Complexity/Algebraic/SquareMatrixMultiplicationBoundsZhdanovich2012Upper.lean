/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsZhdanovich2012Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Zhdanovich's 2012 bound on the matrix multiplication exponent
-/

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsZhdanovich2012Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((2373 : ℝ) / 1000) :=
  zhdanovich2012Upper ℚ

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((2373 : ℝ) / 1000) :=
  zhdanovich2012Upper (ZMod 2)

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsZhdanovich2012Upper
