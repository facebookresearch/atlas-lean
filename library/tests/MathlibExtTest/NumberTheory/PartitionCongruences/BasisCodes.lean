/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.BasisCodes

/-!
# The two swapped pivots and the first twisted input
-/

open MathlibExt.PartitionCongruences.Packed

example : digit (elevenCode 6 5) 5 = 1 ∧ digit (elevenCode 6 6) 4 = 1 := by decide +kernel

example : row 5 (shift 5 36 1 (etaCode 5 36 25)) (powerCode 5 6) 1 0 = true := by
  decide +kernel
