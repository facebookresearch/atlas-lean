/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Layout

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- A west-going arm with one logical unit of length has twelve tile steps.
private def west : Tile.Run := ⟨(1, 0), (0, 0)⟩

example : west.locate 0 = (17, 5) ∧ west.locate 12 = (5, 5) := by decide

example (w : Wire) : ∃! j : Fin w.count, w.pos west.pitch j.val ≤ 8 ∧
    8 < w.pos west.pitch (j.val + 1) := Tile.Run.link_unique (by decide) w (by decide)
