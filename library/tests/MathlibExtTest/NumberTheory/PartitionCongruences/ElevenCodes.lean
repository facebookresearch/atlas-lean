/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenCodes

/-!
# Low terms of the first coordinate
-/

open MathlibExt.PartitionCongruences.Packed

example : digit (firstCode 12) 1 = 1 ∧ digit (firstCode 12) 4 = 63 ∧
    digit (firstCode 12) 5 = 64 := by decide +kernel
