/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Emit
import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Glue

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree
open Circuit Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec threeColorabilityK4ClawDiamondFreeDec :=
  satDec_polyManyOneRed_threeColorabilityK4ClawDiamondFree

example : input (encodeE 2 [(0, 1), (1, 0), (0, 1)]) 2 = (0, 1) := by decide

example : WellFormed (graph 2 3 (fun j => [(0, 1), (1, 0), (0, 1)].getD j (0, 0))) := by
  apply wellFormed
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide
