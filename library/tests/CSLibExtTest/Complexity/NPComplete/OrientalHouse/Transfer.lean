/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Transfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

example : Across (layers (some true)) [false, true] [true, true] :=
  (layers_iff ..).mpr (by decide +kernel)

example : ¬ Across (layers none) [true, false] [true, false] := by
  rw [layers_iff, Logic.run_eq]
  decide

example : Logic.act (List.replicate 6 true) (.nand 0) = none := by decide
