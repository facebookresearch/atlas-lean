/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Readout

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def chart : Stencil where
  height := 2
  start := (0, 0)
  finish := (1, 0)
  strip u _ _ west east mask :=
    [(u, if west then 1 else if east then 2 else 0), (3, if mask == some false then 4 else 0)]

-- Two adjacent crossings see different boundaries and opposite literal signs.
example : (chart.board 1 2 [true, false, false, true]).2.2 =
    [[(0, 1), (3, 0), (0, 2), (3, 4)], [(1, 1), (3, 0), (1, 2), (3, 4)]] := by decide
