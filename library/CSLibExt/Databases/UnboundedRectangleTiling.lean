/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Disjoint

/-!
# Unbounded rectangle tiling

The first coordinate runs across a row and the second runs down a column. Both designated
tiles lie on the left edge of a valid tiling.
-/

@[expose] public section

namespace Cslib.Databases

universe u

/-- **Rectangle tiling system.** A finite set of tiles carries two disjoint subsets for the
left and right borders and two binary relations for horizontal and vertical neighbours.
The start and finish are tiles, not necessarily distinct. Neither is required to belong to a
border set as part of the input. Either border set may be empty.

Source: [G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*
(TODS 2022, Oxford accepted manuscript, §5, p. 22)][berger2022vadalog],
[the same work (PODS 2019, Oxford accepted manuscript, §5, p. 10)][berger2019vadalog] and
[the preprint (arXiv:1809.05951v1, §5, p. 10)][berger2018vadalog].
Publisher versions (not read; unverified). -/
structure RectangleTilingSystem where
  /-- Tile types, which may be used repeatedly. -/
  Tile : Type u
  [finite_tile : Finite Tile]
  /-- Tiles allowed on the left edge. -/
  left : Set Tile
  /-- Tiles allowed on the right edge. -/
  right : Set Tile
  /-- No tile serves both borders. -/
  disjoint : Disjoint left right
  /-- Allowed pairs in left-to-right order. -/
  horizontal : Tile → Tile → Prop
  /-- Allowed pairs in top-to-bottom order. -/
  vertical : Tile → Tile → Prop
  /-- Required top-left tile. -/
  start : Tile
  /-- Required bottom-left tile. -/
  finish : Tile

attribute [instance] RectangleTilingSystem.finite_tile

namespace RectangleTilingSystem

/-- **Tiling a rectangle.** For natural numbers $w,h$, assign a tile to each cell of a rectangle
of width $w+1$ and height $h+1$. Here columns and rows are numbered from zero, in that order.
The left column starts with the start tile and ends with the finish tile. In each row the
first tile belongs to the left border set and the last to the right border set. Consecutive
tiles in each row must satisfy the horizontal relation from left to right, and consecutive
tiles in each column must satisfy the vertical relation from top to bottom. A single column
has both border tests and no horizontal pairs; a single row has both endpoint tests and no
vertical pairs.

Source: [G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*
(TODS 2022, Oxford accepted manuscript, §5, p. 22)][berger2022vadalog] for all conditions,
including the directions of the relations. See also the border, endpoint and adjacency
conditions in [the conference paper (PODS 2019, Oxford accepted manuscript, §5,
p. 10)][berger2019vadalog] and [the preprint (arXiv:1809.05951v1, §5, p. 10)][berger2018vadalog].
Publisher versions (not read; unverified). -/
def IsTiling (S : RectangleTilingSystem) {w h : ℕ}
    (f : Fin (w + 1) → Fin (h + 1) → S.Tile) : Prop :=
  f 0 0 = S.start ∧ f 0 (Fin.last h) = S.finish ∧
  (∀ i, f 0 i ∈ S.left ∧ f (Fin.last w) i ∈ S.right) ∧
  (∀ (j : Fin w) i, S.horizontal (f j.castSucc i) (f j.succ i)) ∧
  (∀ j (i : Fin h), S.vertical (f j i.castSucc) (f j i.succ))

/-- **Unbounded rectangle tiling.** The input consists of a finite set of tiles, disjoint left
and right border sets, horizontal and vertical relations on tiles, and start and finish tiles.
Is there a rectangle of positive width and height filled with these tiles, with the start at
the top left and the finish at the bottom left? The first and last columns must use only left
and right border tiles respectively. Each horizontal step to the right and each vertical step
down must follow the corresponding relation. Neither dimension is fixed in advance.

Source: [G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*
(TODS 2022, Oxford accepted manuscript, §5, p. 22)][berger2022vadalog],
[the same work (PODS 2019, Oxford accepted manuscript, §5, p. 10)][berger2019vadalog] and
[the preprint (arXiv:1809.05951v1, §5, p. 10)][berger2018vadalog].
Publisher versions (not read; unverified). -/
def UnboundedTiling (S : RectangleTilingSystem) : Prop :=
  ∃ (w h : ℕ) (f : Fin (w + 1) → Fin (h + 1) → S.Tile), S.IsTiling f

end RectangleTilingSystem

end Cslib.Databases
