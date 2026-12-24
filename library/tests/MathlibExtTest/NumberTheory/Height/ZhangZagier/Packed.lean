/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.ZhangZagier.Packed

open MathlibExt.NumberTheory.Height.ZhangZagier

-- Equal totals need not imply a bound: the linear term counts less than the constant term.
example : checkPrefixes 4 2 240 15 0 0 := by decide +kernel
example : checkPrefixes 4 2 15 240 0 0 = false := by decide +kernel

-- The polynomial 2t - 1 vanishes at the right endpoint of the first half of the grid.
example : checkCell 0 262144 0 [([0, 1], 2, 1)] := by decide +kernel
example : checkCell 0 262145 0 [([0, 1], 2, 1)] = false := by decide +kernel

-- Even equal constant terms are rejected if they could overflow a slot.
example : checkCell 0 1 (2 ^ 256) [([], 0, 2 ^ 256)] = false := by decide +kernel
