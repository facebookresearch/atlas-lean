/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP

/-!
# Intersection graph for segments on a grid: verifier tests

These examples run the check on decoded instances and certificates. The empty bit string is
also tested against the instance and certificate decoders and the decision problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid

example : intersectionGraphForSegmentsOnAGridDec ∈ Cslib.Complexity.NP :=
  intersectionGraphForSegmentsOnAGrid_mem_NP

-- `n` vertices on the `2 × 2` grid.
private def inst (n : ℕ) (es : List (ℕ × ℕ)) : Inst := (n, es, 2, 2)

-- Vertex 0 lies on the bottom row and vertex 1 on the left column; they meet at `(1, 1)` and
-- cover three of the four grid points.
private def certA : Cert :=
  ([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
    [(1, 1), (2, 1), (1, 2)])

-- Exactly as many free grid points as isolated vertices passes; one isolated vertex more does
-- not, while a drawing covering only two points makes room for it.
example : check (inst 3 [(0, 1)]) certA = true := by decide

example : check (inst 4 [(0, 1)]) certA = false := by decide

example : check (inst 4 [(0, 1)])
    ([(0, ((1, 1), (1, 1)), 1, [(1, 1)]), (1, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)])],
      [(1, 1), (2, 1)]) = true := by decide

-- Meeting segments without an edge, an edge whose segments miss each other, a repeated segment
-- and a segment off the grid are rejected.
example : check (inst 3 []) certA = false := by decide

example : check (inst 3 [(0, 1)])
    ([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((2, 2), (2, 2)), 1, [(2, 2)])],
      [(1, 1), (2, 1), (2, 2)]) = false := by decide

example : check (inst 3 [(0, 1)])
    ([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)])],
      [(1, 1), (2, 1)]) = false := by decide

example : check (inst 3 [(0, 1)])
    ([(0, ((1, 1), (3, 1)), 3, [(1, 1), (2, 1), (3, 1)]), (1, ((1, 1), (1, 2)), 2,
      [(1, 1), (1, 2)])], [(1, 1), (2, 1), (3, 1), (1, 2)]) = false := by decide

-- The vertex list computed from the rows must have no repeats, even if the rows agree.
example : check (inst 1 [])
    ([(0, ((1, 1), (1, 1)), 1, [(1, 1)]), (0, ((1, 1), (1, 1)), 1, [(1, 1)])],
      [(1, 1)]) = false := by decide

-- A row listing only some grid points of its segment is rejected, whether its count is the
-- segment's or the list's.
example : check (inst 3 [(0, 1)])
    ([(0, ((1, 1), (2, 1)), 2, [(1, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
      [(1, 1), (1, 2)]) = false := by decide

example : check (inst 3 [(0, 1)])
    ([(0, ((1, 1), (2, 1)), 1, [(1, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
      [(1, 1), (1, 2)]) = false := by decide

-- Large binary numbers: a million isolated vertices fit a `1000 × 1000` grid, one more does not.
example : check (1000000, [], 1000, 1000) ([], []) = true := by decide

example : check (1000001, [], 1000, 1000) ([], []) = false := by decide

-- Malformed input: an undecodable pair of strings, a loop, and an endpoint out of range.
example : bitDecode (α := Inst) [] = none ∧ bitDecode (α := Cert) [] = none := by decide

example : intersectionGraphForSegmentsOnAGridDec [] = false := rfl

example : check (inst 3 [(0, 0)])
    ([(0, ((1, 1), (1, 1)), 1, [(1, 1)])], [(1, 1)]) = false := by decide

example : check (inst 1 [(0, 1)]) certA = false := by decide

end CSLibExtTest.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP
