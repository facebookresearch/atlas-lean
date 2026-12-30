/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic

/-!
# Weighted square grids

A unary side length bounds the work of enumerating the cells. A listed link starts at a
cell and runs east or north. Only the magnitude is specified, not the flow direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

/-- A side length encoded as the length of a Boolean list, and links `(x,y,north,weight)`
with `north = false` for an eastward link. -/
abbrev Grid := List Bool × List (ℕ × ℕ × Bool × ℕ)

/-- The side length `n` is at least eight. Each listed link starts at `(x,y)` with
`3 ≤ x`, `3 ≤ y`, `x + 4 < n` and `y + 4 < n`. Its magnitude is one or two and is
unique for its start and axis, though identical records may repeat. -/
def Grid.Valid (d : Grid) : Prop :=
  8 ≤ d.1.length ∧
    (∀ x y b w, (x, y, b, w) ∈ d.2 → 3 ≤ x ∧ 3 ≤ y ∧ x + 4 < d.1.length ∧
      y + 4 < d.1.length ∧ (w = 1 ∨ w = 2)) ∧
    ∀ x y b w v, (x, y, b, w) ∈ d.2 → (x, y, b, v) ∈ d.2 → w = v

/-- Integer flows on the positive coordinate links have exactly the listed magnitudes,
vanish on all unlisted links, and balance at every cell, using zero incoming flow at
the left and bottom boundaries. -/
def Grid.Balanced (d : Grid) : Prop :=
  ∃ f : ℕ → ℕ → Bool → ℤ,
    (∀ x y b w, (x, y, b, w) ∈ d.2 → (f x y b).natAbs = w) ∧
    (∀ x y b, f x y b ≠ 0 → ∃ w, (x, y, b, w) ∈ d.2) ∧
    ∀ x y, f x y false + f x y true =
      (if x = 0 then 0 else f (x - 1) y false) + (if y = 0 then 0 else f x (y - 1) true)

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
