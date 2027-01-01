/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.Residue

open MetaMathlibExt.PrimitivePairs.Residue

-- In the quadratic relation X² = 2 + 3X in characteristic five, Y = 3 + 3X.
example : quad 5 [2, 3] = [3, 3] := by decide +kernel

-- In characteristic two, X² = X forces the empty product with its two initial
-- factors to vanish.
example : zero 2 (test 2 [0, 1] 2 []) = true := by decide +kernel

example : zero 2 (test 2 [1, 1, 0] 8 [7]) = false := by decide +kernel

example : zero 5 (test 5 [0, 1, 0, 0, 0] 5 [2]) = true := by decide +kernel
