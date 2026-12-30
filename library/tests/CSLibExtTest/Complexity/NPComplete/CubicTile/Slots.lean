/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Slots

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- Neither vertical direction is available on a one-row grid.
example : hasVertical true (m := 1) (n := 1) (0, 0) = false ∧
    hasVertical false (m := 1) (n := 1) (0, 0) = false := by decide

-- The westernmost cell is last on the odd row.
example : (mode (m := 2) (n := 2) [] (1, 0)).incoming = true ∧
    (mode (m := 2) (n := 2) [] (1, 0)).outgoing = false := by decide

example : Reserved (mode (m := 3) (n := 2) [] (2, 1)) false 1407 := by
  apply (reserved_iff ..).mpr
  exact ⟨(1, 1), 1410, .inr (.down (i := 1) ⟨rfl, rfl⟩ rfl le_rfl)⟩

-- The two tails occupy different slots when both a seam and its extensions exist.
example {z : Mode} (h : z.tails = true) : 1407 ∈ occupied z ∧ 1409 ∈ occupied z := by
  constructor
  · exact mem_occupied.mpr ⟨false, .inl (by simp [Reserved, vertical, h])⟩
  · exact mem_occupied.mpr ⟨true, .inr ⟨23, by simp [Inside, TailEdge, h]⟩⟩

example (z : Mode) : (occupied z).card / 2 * 2 = (occupied z).card := by
  obtain ⟨k, hk⟩ := occupied_even z
  omega
