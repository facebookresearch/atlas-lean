/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsCoppersmith1982Exponent
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

-- Interpolation is over an infinite extension, but the circuit bound holds even over two elements.
example : HasRectangularCircuitExponent (ZMod 2) (172 / 1000) 2 := by
  apply (rectangularCircuitExponent_le_iff (ZMod 2) (by norm_num) (by norm_num)).mp
  simp [coppersmith1982Exponent]

example : ENNReal.ofReal (172 / 1000) ≤ dualCircuitExponent ℚ :=
  le_dualCircuitExponent ℚ (by norm_num) (coppersmith1982Exponent ℚ)
