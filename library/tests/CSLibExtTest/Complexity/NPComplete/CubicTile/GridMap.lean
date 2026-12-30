/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.GridMap

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- A single cell closes the cycle with an increasing pair.
example (bits : List Bool) : (0, 26375) ∈ edges 1 1 bits := by
  rw [mem_edges]
  exact ⟨by decide, by decide, by decide, .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩

-- Neither reversal nor a vertex at the exclusive upper bound is emitted.
example (bits : List Bool) : (26375, 0) ∉ edges 1 1 bits ∧ (0, 26376) ∉ edges 1 1 bits := by
  simp [mem_edges, order]

-- The threshold scales with the number of blocks.
example (bits : List Bool) : (instanceOf 2 3 bits).2.2 = 55074 := rfl
