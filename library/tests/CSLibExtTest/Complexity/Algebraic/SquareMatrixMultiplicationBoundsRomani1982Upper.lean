/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsRomani1982Upper
import Mathlib.Algebra.Field.ZMod

namespace CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsRomani1982Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

#check @romani1982Upper
#print axioms romani1982Upper

-- The signs in the construction also work in characteristic two.
example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((25166 : ℝ) / 10000) :=
  romani1982Upper (ZMod 2)

example : squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((25166 : ℝ) / 10000) :=
  romani1982Upper ℚ

end CSLibExtTest.Complexity.Algebraic.SquareMatrixMultiplicationBoundsRomani1982Upper
