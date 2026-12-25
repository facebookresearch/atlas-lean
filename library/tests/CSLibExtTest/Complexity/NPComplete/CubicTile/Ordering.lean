/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Ordering

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- In the middle row the physical columns run from right to left.
example : rank (m := 3) (n := 3) (1, 2) = 3 ∧ rank (m := 3) (n := 3) (1, 0) = 5 := by
  decide

example : rank (m := 1) (n := 1) (0, 0) = 0 := by decide

-- On the odd-to-even seam the leftmost column is the inner pair.
example : rank (m := 3) (n := 3) (2, 0) < rank (m := 3) (n := 3) (2, 2) := by
  apply South.nested (x := (1, 2)) (u := (1, 0))
  all_goals first | decide | unfold South; decide

-- A common site cannot send two lower incidences through the same slot.
example {odd neg : Bool} {v w t : ℕ} (hw : w ∈ Book.fan odd neg v)
    (ht : t ∈ Book.fan odd neg v) (hne : w ≠ t) :
    Book.slot odd neg v w ≠ Book.slot odd neg v t := by
  intro he
  exact hne (Book.anchor_inj hw ht (by simp [Book.anchor, he])).2

-- Horizontal links at reversed slots run east-to-west in the odd row.
example : Link (m := 2) (n := 2) true (1, 1) 17 (1, 0) 2 :=
  Link.across (i := 1) rfl (by decide) (by decide)

-- Alternating vertical seams use disjoint pairs of slots.
example : Link (m := 3) (n := 1) true (0, 0) 8 (1, 0) 11 ∧
    Link (m := 3) (n := 1) false (1, 0) 1410 (2, 0) 1407 :=
  ⟨Link.down (i := 0) ⟨rfl, rfl⟩ rfl (by decide), Link.down (i := 1) ⟨rfl, rfl⟩ rfl (by decide)⟩
