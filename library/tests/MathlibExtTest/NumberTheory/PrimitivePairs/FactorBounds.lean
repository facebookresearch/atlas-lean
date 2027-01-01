/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.FactorBounds

open MetaMathlibExt.PrimitivePairs

-- A zero or negative sieve density rules out an empty core.
example : sizeLimit [2] = 64 := by decide +kernel

example : sizeLimit [2, 5] = 860 := by decide +kernel

example : sizeLimit [2, 3, 5, 7, 11, 13, 17, 19, 23] = 196664977 := by decide +kernel

example : sizeLimit [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] =
    35568137380 := by decide +kernel
