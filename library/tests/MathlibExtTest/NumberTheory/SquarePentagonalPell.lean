/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarePentagonalPell

-- 9801 is the 81st pentagonal number and the square of 99.
example : (Nat.squarePentagonalPellEquiv ⟨(81, 99), by decide +kernel⟩).val = (485, 198) := rfl

-- A genuine Pell solution rejected by the residue condition.
example : 49 ^ 2 = 6 * 20 ^ 2 + 1 ∧ 49 % 6 ≠ 5 := by decide
