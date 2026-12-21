/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

open MetaMathlibExt.BitstringEncoding

example : connectedEdgeSubgraphMaxDegreeThreeDec ∈ Cslib.Complexity.NP :=
  connectedEdgeSubgraphMaxDegreeThree_mem_NP

private def singleEdge : Instance := (2, [(1, 0)], 1)

-- Two adjacent vertices are the two edges of a three-vertex path.
private def pathCert (d : ℕ) (e : ℕ × ℕ) : Cert :=
  ([(1, 0)], 3, [(0, 0, (0, 1), [1], []), (1, d, e, [0], [0])])

example : runCertificate (bitEncode singleEdge, bitEncode (pathCert 1 (1, 2))) = true := by
  apply (runCertificate_iff ..).mpr
  refine ⟨singleEdge, pathCert 1 (1, 2), bitDecode_bitEncode _, bitDecode_bitEncode _, ?_⟩
  simp [accepts, rowOK, related, same, meet, singleEdge, pathCert]
  decide

-- Reversing an edge of the root graph does not create a second edge.
example : ¬ accepts singleEdge (pathCert 1 (1, 0)) := by
  simp [accepts, rowOK, related, same, meet, singleEdge, pathCert]

-- Vertex one needs a strictly shallower neighbour.
example : ¬ accepts singleEdge (pathCert 0 (1, 2)) := by
  simp [accepts, rowOK, related, same, meet, singleEdge, pathCert]

-- A reversed input edge still has to be covered by both neighbour lists.
example : ¬ accepts singleEdge
    ([(1, 0)], 3, [(0, 0, (0, 1), [], []), (1, 1, (1, 2), [0], [0])]) := by
  simp [accepts, rowOK, related, same, meet, singleEdge]

-- The records cannot silently omit a trailing isolated vertex.
example : ¬ accepts (3, [(1, 0)], 1) (pathCert 1 (1, 2)) := by
  simp [accepts, rowOK, related, same, meet, pathCert]

example (w : List Bool) : runCertificate ([], w) = false := rfl

example (x : List Bool) : runCertificate (x, []) = false := by
  have h : bitDecode (α := Cert) [] = none := rfl
  simp [runCertificate, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree
