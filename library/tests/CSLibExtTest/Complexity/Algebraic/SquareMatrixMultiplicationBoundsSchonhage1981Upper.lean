/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsSchonhage1981Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Schönhage's 1981 bound over the rationals and the field with two elements
-/

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsSchonhage1981Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent ℚ ≤
    ENNReal.ofReal (Real.log 140600 / Real.log 110) :=
  schonhage1981Upper ℚ

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal (Real.log 140600 / Real.log 110) :=
  schonhage1981Upper (ZMod 2)

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsSchonhage1981Upper
