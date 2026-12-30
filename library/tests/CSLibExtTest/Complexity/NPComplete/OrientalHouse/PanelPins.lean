/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.PanelPins

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The first accumulator is read after the negative segment, not at the cap.
example (P : Plan) (i : ℕ) (hi : i < P.rows) :
    P.drawing.point (P.patches.pin i 0 .west) = Plan.origin i 0 + (4, 544) := by
  simp [Plan.patches, Plan.pin, hi, P.width, Plan.flags, locatePatch, Location.pin,
    Drawing.point, Plan.drawing, Tile.Run.shift]
