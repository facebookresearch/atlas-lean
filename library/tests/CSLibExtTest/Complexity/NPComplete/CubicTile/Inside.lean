/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Inside

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- At a vertical boundary the tails form a single pair.
example {z : Mode} (h : z.tails = false) : Inside z true 1409 1412 := by
  simp [Inside, TailEdge, h]

-- Both extensions are present in a paired cell, in reverse order.
example {z : Mode} (h : z.tails = true) :
    Inside z true 20 1412 ∧ Inside z true 23 1409 := by
  simp [Inside, TailEdge, h]

-- The adjacent tail slot is reserved for a seam, even on the other page.
example (z : Mode) (p : Bool) (b : ℕ) : ¬ Inside z p 1410 b :=
  fun h => h.free.2.2.2.2.2.2.2 rfl

-- A boundary tail cannot simultaneously belong to a lower edge.
example {z : Mode} (h : z.tails = false) (b : ℕ) : ¬ Inside z false 1409 b := by
  have hu : Inside z true 1409 1412 := by simp [Inside, TailEdge, h]
  intro hl
  have := (hu.unique hl).1
  contradiction
