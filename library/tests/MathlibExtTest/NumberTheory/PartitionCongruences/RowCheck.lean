/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.RowCheck

/-!
# A passing and a failing digit at the initial pivot
-/

open MathlibExt.PartitionCongruences.Packed

example : cell 11 1 0 2 11 = true ∧ cell 11 1 0 2 1 = false := by decide

example : check 5 1 0 (fun _ ↦ radix) 1 1 (5 * radix) = true := by decide +kernel
