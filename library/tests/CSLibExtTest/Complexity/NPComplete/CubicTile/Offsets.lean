/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Offsets

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- Different masks can change the internal offsets but not the block length.
example (z w : Mode) : z.offset 471 = w.offset 471 := by rw [z.offset_end, w.offset_end]

example (bits : List Bool) : (∑ g : Site 2 3, (groupShape bits g).score) = 53694 := by
  rw [total_score]

-- The very last vertex exists, also for the one-cell case.
example (bits : List Bool) :
    ∃ g : Site 1 1, ∃ a < (groupShape bits g).size, vertex bits g a = 26375 :=
  exists_vertex bits (by decide)

example {g h : Site 2 3} {bits : List Bool} {a b : ℕ}
    (ha : a < (groupShape bits g).size) (hb : b < (groupShape bits h).size)
    (hne : g ≠ h) : vertex bits g a ≠ vertex bits h b :=
  fun he => hne (vertex_inj ha hb he).1
