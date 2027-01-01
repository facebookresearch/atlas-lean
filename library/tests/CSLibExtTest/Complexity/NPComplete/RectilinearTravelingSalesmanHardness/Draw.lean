/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Draw

/-! # Ordering of banks and translated passes -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes Emit

example (p : Patch) (hw : p.w = width) (b : Bool) :
    draw b 3 7 (copies p 2) = draw b 3 7 p ++ draw b 39 7 p := by
  rw [repeated hw]
  change _ ++ (_ ++ []) = _
  rw [List.append_nil]

example (b : Bool) : draw b 0 12 (reset 4) = boundary b 12 4 .reset .wire :=
  draw_ends b 12 4 .reset .wire rfl rfl

example : draw true 0 132 (layer 1 3 none) =
    repeatLane true 0 132 1 straight ++
      (draw true 36 132 (pair none) ++ repeatLane true 108 132 3 straight) :=
  draw_layer ..
