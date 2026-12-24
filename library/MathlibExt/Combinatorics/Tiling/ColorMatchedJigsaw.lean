/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LunnonDimensionDecomposition
public import Mathlib.Data.Fin.VecNotation

/-!
# Color-matched square jigsaw tilings

A jigsaw piece is a unit square with a color on each of its four edges. The palette is
`{0, 1, …, c, 1̄, …, c̄}`; here the color `0` is the integer `0`, the color `i` is the integer `i`
and the color `ī` is the integer `-i`, so a finite set of pieces uses colors of an integer palette
`{-c, …, c}` for `c` the largest absolute value that occurs. A tiling of a finite polyomino region
`R` by a finite set `S` of pieces uses as many copies of each piece as needed, each translated and
turned by a multiple of a quarter turn (a piece is not reflected). At every interior edge the two
colors are `i` and `ī` for some `i > 0`, and every edge on the boundary of `R` has color `0`; in
particular, two zeros do not match across an interior edge. The decision problem gives `S`, not
`R`: does some polyomino region have such a tiling?

## Main definitions

* `ColorMatchedJigsaw.Piece`, `ColorMatchedJigsaw.Piece.rotate`: a piece and its quarter turns.
* `ColorMatchedJigsaw.Matches`: two colors that match across an interior edge.
* `ColorMatchedJigsaw.neighbor`: the cell across a side of a cell of the grid.
* `ColorMatchedJigsaw.IsTiling`: a tiling of a region by turned pieces of a set.
* `ColorMatchedJigsaw.Tileable`: some polyomino region has a tiling by the set.

## References

* [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of Generalized
  Common Shape Puzzles* (§4.1, pp. 5–6)][banbara2023generalized]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ColorMatchedJigsaw

open MetaMathlibExt

/-- A jigsaw piece: a unit square with an integer color on each of its four edges, indexed
clockwise from the top: `0` top, `1` right, `2` bottom, `3` left. The color `0` is `0`, the color
`i` is the integer `i` and the color `ī` is `-i`.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, p. 5, the palette and the pieces)][banbara2023generalized].
-/
abbrev Piece : Type := Fin 4 → ℤ

/-- The piece `p` turned by `k` quarter turns clockwise: the color on side `d` of the result is
the color on side `d - k` of `p`, so that one quarter turn moves the top color to the right side.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, p. 6, the alignment of the pieces by rotation in the
proof of Lemma 3)][banbara2023generalized]. -/
def Piece.rotate (k : Fin 4) (p : Piece) : Piece := fun d => p (d - k)

/-- Two colors match across an interior edge when they are `i` and `ī` for some `i > 0`: they are
opposite nonzero integers. In particular two zeros do not match.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, p. 5, the matching rule)][banbara2023generalized]. -/
def Matches (a b : ℤ) : Prop := a ≠ 0 ∧ a + b = 0

/-- The cell across the side `d` of the cell `x` of the grid `ℤ²`: the cell above, to the right,
below or to the left of `x` for `d = 0, 1, 2, 3`.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, p. 6, the cells of a polyomino region and the edges they
share)][banbara2023generalized]. -/
def neighbor (x : latticeCell 2) (d : Fin 4) : latticeCell 2 :=
  fun j => x j + (![![0, 1], ![1, 0], ![0, -1], ![-1, 0]] : Fin 4 → Fin 2 → ℤ) d j

/-- The placement `t` is a tiling of the region `R` by turned copies of the pieces of `S`: the
piece `t x` on each cell `x` of `R` is a piece of `S` turned by a multiple of a quarter turn;
across every edge between two cells of `R` the two colors match, and every edge between a cell of
`R` and a cell outside `R` has color `0`. The source does not say whether a piece may be
reflected; here a piece is only turned, never reflected.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, pp. 5–6, the problem definition before
Lemma 3)][banbara2023generalized]. -/
def IsTiling (S : Finset Piece) (R : Finset (latticeCell 2)) (t : latticeCell 2 → Piece) :
    Prop :=
  (∀ x ∈ R, ∃ p ∈ S, ∃ k : Fin 4, t x = p.rotate k) ∧
    (∀ x ∈ R, ∀ d : Fin 4, neighbor x d ∈ R → Matches (t x d) (t (neighbor x d) (d + 2))) ∧
    ∀ x ∈ R, ∀ d : Fin 4, neighbor x d ∉ R → t x d = 0

/-- The decision problem: some polyomino region, a nonempty face-connected finite set of cells of
`ℤ²`, has a tiling by turned copies of the pieces of `S`. The pieces are given, not the region,
and the palette is the one of the pieces of `S`.

Source: [M. Banbara, S. Minato, H. Ono and R. Uehara, *On the Computational Complexity of
Generalized Common Shape Puzzles* (§4.1, p. 6, the problem Input and
Output)][banbara2023generalized]. -/
def Tileable (S : Finset Piece) : Prop :=
  ∃ R : Finset (latticeCell 2), isPolycubeCells 2 R ∧ ∃ t, IsTiling S R t

end MathlibExt.Combinatorics.ColorMatchedJigsaw
