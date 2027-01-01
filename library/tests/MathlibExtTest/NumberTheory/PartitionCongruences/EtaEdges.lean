/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EtaEdges

/-!
# Tests of the multiplier tables

The exponent one fails at level eleven for translation by one,
whereas exponent twelve passes.
-/

open MathlibExt.PartitionCongruences.Eta

example : valid 11 1 1 1 0 1 = false := by decide +kernel
example : valid 11 12 1 1 0 1 = true := by decide +kernel
example : table 11 121 1 = true := table121
