/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares

-- The signed counts separate an odd level, a level divisible by two, and powers of four.
example : SumSquares.representationNumber 4 3 = 32 ∧ SumSquares.representationNumber 4 6 = 96 ∧
    SumSquares.representationNumber 4 16 = 24 := by
  simp only [SumSquares.representationNumber_four 3 (by decide),
    SumSquares.representationNumber_four 6 (by decide),
    SumSquares.representationNumber_four 16 (by decide)]
  decide +kernel

-- The even formula ignores powers of two in the odd-divisor sum.
example : SumSquares.representationNumber 4 (2 * 12) = 96 := by
  rw [SumSquares.representationNumber_four_double 12 (by decide)]
  decide +kernel
