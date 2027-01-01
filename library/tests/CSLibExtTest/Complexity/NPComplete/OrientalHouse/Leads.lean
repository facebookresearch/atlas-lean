/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Leads

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

example : Assign 2 (some (.nand 0)) [true, true] [false] := by
  rw [assign_iff (by decide)]
  exact (stage_iff (.nand 0) [true, true] [false]).mpr rfl

example : ¬ Assign 2 (some (.nand 0)) [false, true] [false] := by
  rw [assign_iff (by decide)]
  exact fun h => (by decide : Logic.act [false, true] (.nand 0) ≠ some [false])
    ((stage_iff (.nand 0) [false, true] [false]).mp h)
