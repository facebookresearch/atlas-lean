/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.SupportOrder

/-! Check strict nesting and separation of two rigid subgroups. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example : rigid branch [false, true] < rigid branch [false] := by
  rw [lt_iff_le_not_ge, rigid_le, rigid_le]
  simp

example : rigid branch [true] ≠ rigid branch [false] :=
  fun h => (by decide : [true] ≠ [false]) (rigid_injective branch h)
