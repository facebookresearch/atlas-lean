/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.SecondCode

/-!
# The initial coefficients of the second coordinate
-/

open MathlibExt.PartitionCongruences.Packed

example : digit (secondCode 10 (firstCode 10)) 2 = 1 ∧
    digit (secondCode 10 (firstCode 10)) 5 = 93 := by decide +kernel
