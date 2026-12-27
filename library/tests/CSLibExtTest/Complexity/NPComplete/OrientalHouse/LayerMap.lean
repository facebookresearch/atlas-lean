/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.LayerMap

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (i j : ℕ) : Tile.index (Plan.move i j) = Plan.offset i j := by
  have h := Plan.index_move i j 0
  rw [add_zero, show Tile.index 0 = 0 by decide, add_zero] at h
  exact h
