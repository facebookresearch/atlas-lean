/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConstrainedTriangulationMemNP
meta import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationMemNP
meta import Mathlib.Computability.Encoding
meta import MathlibExt.Computability.Complexity

/-! # Tests of the constrained triangulation verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt.BitstringEncoding

private def check (i : ConstrainedTriangulationInstance) (certificate : List Edge) : Bool :=
  verify (bitEncode i, bitEncode certificate)

-- The four corners of a square, with one negative coordinate.
private def square : List Coord :=
  [((0, 1), (0, 0)), ((1, 0), (0, 0)), ((1, 0), (2, 0)), ((0, 1), (2, 0))]

private def boundary : List Edge := [(0, 1), (1, 2), (2, 3), (3, 0)]

#guard check (4, boundary ++ [(0, 2)], square) (boundary ++ [(0, 2)])
-- The available boundary is not maximal among all segments; a diagonal can still be added.
#guard !check (4, boundary, square) boundary
#guard !check (4, boundary ++ [(0, 2), (1, 3)], square) (boundary ++ [(0, 2), (1, 3)])
#guard !check (4, boundary, square) (boundary ++ [(0, 2)])

-- Adjacent collinear edges may meet at their common endpoint, but may not overlap.
private def collinear : List Coord :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0))]

#guard check (3, [(0, 1), (1, 2)], collinear) [(0, 1), (1, 2)]
#guard !check (3, [(0, 1), (0, 2)], collinear) [(0, 1), (0, 2)]

-- A segment ending in the interior of another segment is forbidden.
private def junction : List Coord := collinear ++ [((1, 0), (1, 0))]

#guard !check (4, [(0, 2), (1, 3)], junction) [(0, 2), (1, 3)]

-- Different natural pairs can encode the same integer coordinate.
#guard !check (2, [(0, 1)], [((1, 0), (0, 0)), ((2, 1), (0, 0))]) [(0, 1)]
#guard !check (3, [], collinear.take 2) []
#guard !verify ([true], [])
#guard !verify (bitEncode ((0, [], []) : ConstrainedTriangulationInstance), [true])
#guard check (0, [], []) []

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
