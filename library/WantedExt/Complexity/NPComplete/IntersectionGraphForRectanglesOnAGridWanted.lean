/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INTERSECTION GRAPH FOR RECTANGLES ON A GRID is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND46] INTERSECTION GRAPH FOR SEGMENTS ON A
GRID, p. 219 (comment: "The analogous problem, which asks if `G` is the intersection graph for a
set of rectangles on an `M × N` grid, is also NP-complete [Gavril, 1977a]"), crediting
F. Gavril, "Some NP-complete problems on graphs", Proceedings of the 11th Conference on
Information Sciences and Systems, Johns Hopkins University, Baltimore (1977), 91-95.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid

open MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
  (IntersectionGraphForSegmentsOnAGridInstance Graph)

/-!
# INTERSECTION GRAPH FOR RECTANGLES ON A GRID is NP-complete

INSTANCE: a graph `G = (V, E)` and positive integers `M`, `N`.
QUESTION: is `G` the intersection graph for a set of rectangles on an `M × N` grid, i.e. is
there a one-to-one function `f` that maps each `v ∈ V` to a rectangle
`f(v) = [(x, y), (z, w)]` with corners on the grid, `1 ≤ x ≤ z ≤ M` and `1 ≤ y ≤ w ≤ N`, such
that `{u, v} ∈ E` if and only if the rectangles `f(u)` and `f(v)` intersect?

This is the analogous problem in the comment of [ND46]
(`IntersectionGraphForSegmentsOnAGridWanted`): Garey and Johnson's question for segments, with
the segments replaced by rectangles. The instance type, `IntersectionGraphForSegmentsOnAGrid.Graph`
and `IntersectionGraphForSegmentsOnAGrid.WellFormed` (simple edge list, `M` and `N` positive) are
reused unchanged. A rectangle is given by its lower-left corner `(x, y)` and its upper-right
corner `(z, w)` with the coordinate bounds of the segment version, without its condition that
`x = z` or `y = w`; its points are the closed axis-parallel rectangle `[x, z] × [y, w]`, the
order interval `Set.Icc (x, y) (z, w)` of `ℝ × ℝ` (as in `BoxicityTwoWanted`). As for segments,
whose bounds allow a single point, degenerate rectangles (`x = z` or `y = w`) are allowed. Two
rectangles intersect when they share a point; the "if and only if" is required for distinct
vertices `u ≠ v` (a rectangle always meets itself, while the graph has no loops).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridMemNP`.
-/

/-- **SAT reduces to INTERSECTION GRAPH FOR RECTANGLES ON A GRID.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND46], comment; Gavril (1977).
-/
public theorem_wanted satDec_polyManyOneRed_intersectionGraphForRectanglesOnAGrid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intersectionGraphForRectanglesOnAGridDec

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
