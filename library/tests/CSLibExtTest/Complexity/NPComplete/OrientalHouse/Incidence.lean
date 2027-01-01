/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Incidence

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

example : Physical 2 (some (.dup 1)) [true, false] [true, false, false] := by
  rw [physical_iff (by decide)]
  exact (stage_iff (.dup 1) [true, false] [true, false, false]).mpr rfl

example : Physical 2 (some (.nand 0)) [true, true] [false] := by
  rw [physical_iff (by decide)]
  exact (stage_iff (.nand 0) [true, true] [false]).mpr rfl
