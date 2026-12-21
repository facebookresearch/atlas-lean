/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionShade

open MetaMathlibExt

-- No gap: all levels below the diagonal are occupied.
example : compositionShade [3, 2, 1] = 0 := by decide

-- One tie, one missing cell, then a new record with three cells to its right.
example : compositionShade [4, 3, 1, 3] = 4 := by decide

-- The shadow may persist beyond the end of the list.
example : compositionShade [4, 1] = 5 := by decide

example : totalCompositionShade 0 = 0 := totalCompositionShade_zero

#check totalCompositionShade_generatingFunction (q := 1 / 8) (by norm_num) (by norm_num)
