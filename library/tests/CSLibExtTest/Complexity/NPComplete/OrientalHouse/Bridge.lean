/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Bridge

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

-- A negative literal on a false variable sets the horizontal signal and
-- leaves that same false value on the south lead.
example : Stack (layers (some false)) [false, false] [false, true] := by
  rw [stack_run, Logic.run_eq]
  rfl

example (x : Bool) : ¬ Stack (layers none) [false, x] [x, true] := by
  simp [stack_run, Logic.run_eq]
