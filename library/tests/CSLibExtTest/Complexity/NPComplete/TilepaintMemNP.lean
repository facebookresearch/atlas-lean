/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TilepaintMemNP

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

example : tilepaintDec ∈ Cslib.Complexity.NP := tilepaint_mem_NP

-- Two L-shaped tiles, only one painted. The last table counts down columns.
example : Accept ([[8, 8, 0], [8, 0, 0]], [2, 1], [2, 1, 0])
    (2, 3, [0, 1], [0, 1, 2], [(8, true), (0, false)], [[0, 1, 1], [1, 1, 0]],
      [[0, 1, 2, 2], [0, 1, 1, 1]], [[0, 1, 2], [0, 1, 1], [0, 0, 0]]) := by
  simp [Accept, Valid, Indices, Tree, Beside, Line, Step, Black, entry, List.getD]

-- Omitting a cell from a line cannot evade the prefix-count check.
example : ¬Indices [0, 2] 3 := by simp [Indices]

-- Two disconnected pieces of one tile cannot both be roots.
example : ¬Tree [[8, 0, 8]] [[0, 0, 0]] [0] [0, 1, 2] := by
  simp [Tree, entry, List.getD]

-- An all-black pair needs an increment at both cells, even with the correct final count.
example : ¬Line [0, 1] 2 2 (fun _ => True) (entry [[0, 0, 2]] 0) := by
  simp [Line, Step, entry, List.getD]

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
