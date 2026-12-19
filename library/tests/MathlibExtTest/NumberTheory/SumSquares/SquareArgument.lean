/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.SquareArgument

example : SumSquares.representationNumber 2 (65 ^ 2) = 36 := by
  rw [SumSquares.representationNumber_two_square_arg (by decide)]; decide +kernel

example : SumSquares.representationNumber 2 (9 ^ 2) = 4 := by
  rw [SumSquares.representationNumber_two_square_arg (by decide)]; decide +kernel
