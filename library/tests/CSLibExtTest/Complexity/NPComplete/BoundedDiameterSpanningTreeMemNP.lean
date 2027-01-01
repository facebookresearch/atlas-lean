/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP

/-!
# Tests of the bounded-diameter spanning tree certificate

The three-vertex path uses both orientations of listed edges. In addition to the two bounds,
exercise the listed edges, the coverage and the steps of the distance table, the well-formedness
of the instance and the one-vertex case.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP

open MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree

private def path (d b : ℕ) : BoundedDiameterSpanningTreeInstance :=
  (3, [(0, 1, 5), (2, 1, 8)], d, b)

private def witness : Cert :=
  ([(0, 1, 5), (2, 1, 8)],
    [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 0), (1, 2, 1), (2, 0, 2), (2, 1, 1),
      (2, 2, 0)])

example : check (path 2 13) witness = true := by decide

example : check (path 1 13) witness = false := by decide
example : check (path 2 12) witness = false := by decide

-- A forged edge weight would fit under the budget but is not in the input.
example : check (path 2 12) ([(0, 1, 4), (2, 1, 8)], witness.2) = false := by decide

-- A repeated edge gives the right edge count but does not reach the third vertex.
example : check (path 2 13) ([(0, 1, 5), (0, 1, 5)], witness.2) = false := by decide

-- Every supplied record is a root, but the table omits pairs.
example : check (path 2 13) (witness.1, [(0, 0, 0)]) = false := by decide

-- Every pair is covered, but the forged record `(0, 2, 1)` has no step of smaller distance.
example : check (path 1 13) (witness.1,
    [(0, 0, 0), (0, 1, 1), (0, 2, 1), (1, 0, 1), (1, 1, 0), (1, 2, 1), (2, 0, 1), (2, 1, 1),
      (2, 2, 0)]) = false := by decide

-- An input that lists an edge in both orientations is malformed.
example : check (2, [(0, 1, 5), (1, 0, 5)], 1, 5)
    ([(0, 1, 5)], [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]) = false := by decide

example : check (1, [], 1, 1) ([], [(0, 0, 0)]) = true := by decide

example : boundedDiameterSpanningTreeDec ∈ Cslib.Complexity.NP :=
  boundedDiameterSpanningTree_mem_NP

end CSLibExtTest.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP
