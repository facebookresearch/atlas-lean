/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoormaghtighSieve

open MetaMathlibExt.Goormaghtigh.Sieve

-- For the representation of 31 the scaled difference is 43 - 44, shifted here by 4.
example : (gaps 5 3 4 [3, 4, 8] [4, 8] 7).testBit 3 := by decide +kernel

-- The lower endpoint determines whether the solution at base two survives.
example : clear 3 9 (bases 5 3 [4, 8]) [3, 5, 7] := by decide +kernel
example : clear 2 9 (bases 5 3 [4, 8]) [3, 5, 7] = false := by decide +kernel
