/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.FieldChecks

open MetaMathlibExt.PrimitivePairs

-- A polynomial relation in characteristic two, and one of degree two in odd characteristic.
example : extensionTest 8 [7] 2 [1, 1, 0] = true := by decide +kernel

example : extensionTest 49 [2, 3] 7 [4, 5] = true := by decide +kernel

-- The wrong characteristic must be rejected.
example : extensionTest 49 [2, 3] 5 [4, 5] = false := by decide +kernel

example : obstruction 2 2 [] = true := by decide +kernel

example : obstruction 3 9 [2] = true := by decide +kernel

example : obstruction 2 8 [7] = false := by decide +kernel
