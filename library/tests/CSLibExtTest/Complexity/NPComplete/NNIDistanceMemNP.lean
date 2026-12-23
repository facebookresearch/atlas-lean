/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NNIDistanceMemNP

/-!
# Tests for the NP verifier of NNI DISTANCE

The trees are the quartets `01 | 23` and `02 | 13` on the vertices `0, …, 5`, with leaves
`0, 1, 2, 3` and internal edge `4 - 5`. One nearest neighbor interchange leads from the first to
the second. The verifier runs on encoded instances and encoded certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData)

-- The theorem, in the form stated for the problem.
example : nniDistanceDec ∈ Cslib.Complexity.NP := nniDistance_mem_NP

/-- The quartet `01 | 23`: leaves `0, 1` at vertex `4` and leaves `2, 3` at vertex `5`. -/
private abbrev quartetA : TreeData := (6, [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)], [0, 1, 2, 3])

/-- The quartet `02 | 13`: leaves `0, 2` at vertex `4` and leaves `1, 3` at vertex `5`. -/
private abbrev quartetB : TreeData := (6, [(0, 4), (2, 4), (1, 5), (3, 5), (4, 5)], [0, 1, 2, 3])

/-- The quartet `02 | 13` with the names of the two internal vertices exchanged. -/
private abbrev quartetC : TreeData := (6, [(0, 5), (2, 5), (1, 4), (3, 4), (4, 5)], [0, 1, 2, 3])

-- The vertices of each tree with their distances from vertex `0`.
private abbrev distA : List (ℕ × ℕ) := [(0, 0), (4, 1), (1, 2), (5, 2), (2, 3), (3, 3)]
private abbrev distB : List (ℕ × ℕ) := [(0, 0), (4, 1), (2, 2), (5, 2), (1, 3), (3, 3)]
private abbrev distC : List (ℕ × ℕ) := [(0, 0), (5, 1), (2, 2), (4, 2), (1, 3), (3, 3)]

/-- The interchange of the subtrees at `1` and `2` across the edge `4 - 5`. -/
private abbrev swap : Op := ((4, 1), (5, 2))

/-- The table of the identity of the vertices `0, …, 5`. -/
private abbrev identity : List (ℕ × ℕ) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]

/-- The verifier on an encoded instance and an encoded certificate. -/
private def accepts (i : NNIDistanceInstance) (c : Cert) : Bool :=
  verify (bitEncode i, bitEncode c)

-- The interchange replaces the edges `4 - 1` and `5 - 2` by `4 - 2` and `5 - 1`.
example : run quartetA.2.1 [swap] = ([(0, 4), (4, 2), (5, 1), (3, 5), (4, 5)], true) := by
  decide

/-! ### Accepted certificates -/

-- The interchange meets the bound `1` exactly.
private theorem accepted :
    accepts (4, quartetA, quartetB, 1) ((distA, distB), [swap], identity) = true := by
  decide +kernel

-- An accepted certificate shows that the instance is a yes-instance.
example : nniDistanceDec (bitEncode ((4, quartetA, quartetB, 1) : NNIDistanceInstance)) = true := by
  obtain ⟨i, c, hi, -, h⟩ := verify_iff.1 accepted
  simpa [nniDistanceDec, hi] using checkAt_sound h

-- The final isomorphism may rename the internal vertices.
example : accepts (4, quartetA, quartetC, 1)
    ((distA, distC), [swap], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 5), (5, 4)]) = true := by
  decide +kernel

-- The second of two interchanges acts on the tree that the first one leaves, and undoes it here.
example : accepts (4, quartetA, quartetA, 2)
    ((distA, distA), [swap, ((4, 2), (5, 1))], identity) = true := by
  decide +kernel

-- With taxon `1` at vertex `2` and taxon `2` at vertex `1`, the edges of `02 | 13` form `01 | 23`.
example : accepts (4, quartetA, (6, quartetB.2.1, [0, 2, 1, 3]), 0)
    ((distA, distB), [], [(0, 0), (1, 2), (2, 1), (3, 3), (4, 4), (5, 5)]) = true := by
  decide +kernel

-- A single edge is an unrooted binary tree on two taxa.
example : accepts (2, (2, [(0, 1)], [0, 1]), (2, [(0, 1)], [1, 0]), 0)
    (([(0, 0), (1, 1)], [(0, 0), (1, 1)]), [], [(0, 1), (1, 0)]) = true := by
  decide +kernel

/-! ### Rejected certificates -/

-- One interchange exceeds the bound `0`.
example : accepts (4, quartetA, quartetB, 0) ((distA, distB), [swap], identity) = false := by
  decide +kernel

-- Without the interchange the identity is no isomorphism.
example : accepts (4, quartetA, quartetB, 1) ((distA, distB), [], identity) = false := by
  decide +kernel

-- The two quartets are isomorphic as graphs, but not by a map that keeps the taxa.
example : accepts (4, quartetA, quartetB, 1)
    ((distA, distB), [], [(0, 0), (1, 2), (2, 1), (3, 3), (4, 4), (5, 5)]) = false := by
  decide +kernel

-- The removed pairs must be edges of the current tree: `4 - 2` is an edge only after `swap`.
example : accepts (4, quartetA, quartetB, 1)
    ((distA, distB), [((4, 2), (5, 1))], identity) = false := by
  decide +kernel

-- The removed edge at `4` must not be the internal edge itself.
example : allowed quartetA.2.1 ((4, 5), (5, 2)) = false := by decide

-- A table without the vertex `5` does not show that the first tree is connected.
example : accepts (4, quartetA, quartetB, 1)
    (([(0, 0), (4, 1), (1, 2), (2, 3), (3, 3)], distB), [swap], identity) = false := by
  decide +kernel

/-- The complete graph on `0, …, 3` with three separate edges: it has `n - 1` edges and only degrees
`1` and `3`, but it is not connected. -/
private abbrev notConnected : TreeData :=
  (10, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (6, 7), (8, 9)], [4, 5, 6, 7, 8, 9])

-- Its table fails at the vertex `4`: no neighbor has a smaller number.
example : treeOk 6 notConnected [(0, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2),
    (8, 1), (9, 2)] = false := by
  decide

-- The certificate must be an isomorphism of vertices: here two vertices have the same image.
example : accepts (4, quartetA, quartetB, 1)
    ((distA, distB), [swap], [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 4)]) = false := by
  decide +kernel

-- Bit strings that do not decode are rejected.
example :
    verify (bitEncode ((4, quartetA, quartetB, 1) : NNIDistanceInstance), [true]) = false := by
  decide +kernel

example : verify ([true], bitEncode (((distA, distB), [swap], identity) : Cert)) = false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.NNIDistance
