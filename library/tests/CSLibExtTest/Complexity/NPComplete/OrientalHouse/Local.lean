/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Local

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Plan

-- The same boundary-crossing segment appears in two local frames.
example (i j : ℕ) :
    Tile.Run.shift (origin i (j + 1)) ⟨(-1, 544), (0, 544)⟩ = east i j := by
  simp [Tile.Run.shift, east, origin, Prod.ext_iff]
  omega
