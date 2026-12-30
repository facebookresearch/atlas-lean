/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.YoungTableaux.BetaSet

open MathlibExt.Combinatorics.YoungTableaux.HookLength
open YoungDiagram

-- The beads `4, 3, 1` have the gaps `0, 2` below them: two, two and one of them.
example : ofBetaSet {1, 3, 4} = ofRowLens [2, 2, 1] (by decide) := by
  apply YoungDiagram.ext
  decide

-- Its hook lengths are the differences `4 - 0`, `4 - 2`, `3 - 0`, `3 - 2` and `1 - 0`.
example : (ofBetaSet {1, 3, 4}).cells.val.map (hookLength (ofBetaSet {1, 3, 4})) =
    {4, 2, 3, 1, 1} := by
  rw [map_hookLength_ofBetaSet]
  decide

-- The beads add up to `8`, and there are three pairs of beads.
example : (ofBetaSet {1, 3, 4}).card = 5 := by
  have h := card_ofBetaSet_add_choose {1, 3, 4}
  exact Nat.add_right_cancel (m := 3) h

-- Since `0` is a gap, there is one row for each bead.
example : (ofBetaSet {1, 3, 4}).colLen 0 = 3 := colLen_zero_ofBetaSet (by decide)

-- A bead at `0` has no gap below it and gives no row: the diagram does not determine its beta-set.
example : ofBetaSet {0, 2, 4, 5} = ofBetaSet {1, 3, 4} := by
  apply YoungDiagram.ext
  decide

-- The empty beta-set has the empty diagram.
example : ofBetaSet ∅ = ⊥ := by
  apply YoungDiagram.ext
  decide
