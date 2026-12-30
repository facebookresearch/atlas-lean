/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.Algebraic.ArithmeticFormula
import Mathlib.Data.Rat.Init
import Mathlib.Data.Fin.Basic

/-! # Tests for arithmetic formula trees -/

namespace Cslib.Complexity.Algebraic.ArithmeticFormula

-- `(x₀ + 2) × x₀` uses the input `x₀` twice, at two positions of the tree.
example : IsDivisionFree (mul (add (var 0) (const 2)) (var 0) : ArithmeticFormula ℚ (Fin 1)) := by
  simp [IsDivisionFree]

-- A quotient is not division-free, even when its divisor is a nonzero constant.
example : ¬ IsDivisionFree (div (var 0) (const 2) : ArithmeticFormula ℚ (Fin 1)) := by
  simp [IsDivisionFree]

-- A division anywhere in the tree makes the formula not division-free.
example : ¬ IsDivisionFree
    (sub (const 1) (mul (var 1) (div (var 0) (var 1))) : ArithmeticFormula ℚ (Fin 2)) := by
  simp [IsDivisionFree]

-- The left operand of a difference comes first: `x₀ - x₁` and `x₁ - x₀` are different formulas.
example : (sub (var 0) (var 1) : ArithmeticFormula ℚ (Fin 2)) ≠ sub (var 1) (var 0) := by
  simp

end Cslib.Complexity.Algebraic.ArithmeticFormula
