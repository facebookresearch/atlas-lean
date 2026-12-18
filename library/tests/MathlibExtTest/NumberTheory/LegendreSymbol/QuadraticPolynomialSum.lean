/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LegendreSymbol.QuadraticPolynomialSum

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : ∑ x : ZMod 7, quadraticChar (ZMod 7) (x ^ 2 + x + 1) = -1 := by
  simpa [show (1 : ZMod 7) - 4 ≠ 0 by decide] using
    FiniteField.sum_quadraticChar_quadratic (F := ZMod 7) (by rw [ZMod.ringChar_zmod_n]; decide)
    (a := 1) (by decide) 1 1

example : ∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 2 + 2 * x + 1) = 4 := by
  simpa [show (2 : ZMod 5) ^ 2 - 4 = 0 by decide] using
    FiniteField.sum_quadraticChar_quadratic (F := ZMod 5) (by rw [ZMod.ringChar_zmod_n]; decide)
    (a := 1) (by decide) 2 1
