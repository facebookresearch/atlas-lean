/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.FiniteSlope

/-!
# The two exchanged pivots and the end of the finite range
-/

open MathlibExt.PartitionCongruences

example : indexAt 11 54 = 56 ∧ indexAt 11 55 = 55 ∧ indexAt 11 56 = 57 := by decide

example : needed 11 1 56 58 ≤ supplied 11 1 56 58 :=
  Supported.tail (.inr (.inr rfl)) (by decide) (by decide) (by decide)
