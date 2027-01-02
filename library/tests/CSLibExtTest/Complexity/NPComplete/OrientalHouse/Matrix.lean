/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Matrix

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def square : MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Matrix where
  height := 2
  width := 2
  start := (0, 0)
  finish := (0, 1)
  ink p x := (if p.north && p.west && x.1 == 0 then 2 + x.2 else 4, 0)
  evenH := rfl
  evenW := rfl
  bounds := by decide

-- Endpoint labels are confined to the first patch of the first band.
example : (square.stencil.board 2 2 []).2.2 =
    [[(2, 0), (3, 0), (4, 0), (4, 0)], [(4, 0), (4, 0), (4, 0), (4, 0)],
      [(4, 0), (4, 0), (4, 0), (4, 0)], [(4, 0), (4, 0), (4, 0), (4, 0)]] := by decide
