/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCoppersmithWinograd1990Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Coppersmith–Winograd exponent bound
-/

set_option autoImplicit false

namespace CSLibExtTest.Complexity.Algebraic
namespace SquareMatrixMultiplicationBoundsCoppersmithWinograd1990Upper

open Cslib.Complexity.Algebraic SquareMatrixMultiplicationBoundsWanted

example :
    squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal ((2375477 : ℝ) / 1000000) :=
  coppersmithWinograd1990Upper ℚ

example :
    squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
      ENNReal.ofReal ((2375477 : ℝ) / 1000000) :=
  coppersmithWinograd1990Upper (ZMod 2)

end SquareMatrixMultiplicationBoundsCoppersmithWinograd1990Upper
end CSLibExtTest.Complexity.Algebraic
