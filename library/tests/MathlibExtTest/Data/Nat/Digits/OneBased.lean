/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Data.Nat.Digits.OneBased

example : Nat.ofOneBasedDigits 3 [] = 0 := by decide

-- In the shifted alphabet these lists spell 112 and 3313, respectively.
example : Nat.ofOneBasedDigits 3 [0, 0, 1] = 22 := by decide
example : Nat.ofOneBasedDigits 3 [2, 2, 0, 2] = 102 := by decide

example : Nat.ofOneBasedDigits 1 [0, 0, 0] = 3 := by decide
