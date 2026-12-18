/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionLogBound

-- At n = 1 the strict bound applies; at n = 0 both sides are zero.
example : Real.log (Fintype.card (Nat.Partition 1)) < Real.pi * Real.sqrt (2 / 3) := by
  simpa using Nat.Partition.log_card_lt_pi_mul_sqrt (n := 1) (by decide)

example : ¬ Real.log (Fintype.card (Nat.Partition 0)) < Real.pi * Real.sqrt (2 * (0 : ℝ) / 3) := by
  simp
