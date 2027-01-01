/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Address

open MetaMathlibExt.Complexity.NPComplete.CubicTile Address

-- The snake turns south at the eastern edge. Inside the odd row,
-- the next block is to the west.
example : directions 3 2 3 = (false, true) ∧ directions 3 3 4 = (true, false) ∧
    column 3 3 = 2 ∧ column 3 4 = 1 := by decide

-- The two vertical seams of a middle cell occupy opposite pages.
example : (layout 3 3 [] 4).direct ∧ (layout 3 3 [] 4).tails := by decide

-- The last vertex and the next block's first vertex have extreme offsets.
example : (offset 26375).val = 26375 ∧ (offset 26376).val = 0 := by decide

-- No matching test on a missing row can produce a chord.
example (p : Bool) (a b : ℕ) : ¬Chord 0 4 [] p a b := by
  rw [chord_iff]
  simp [order]
