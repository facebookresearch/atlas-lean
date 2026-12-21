/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteMemNP

/-! # Tests for the bipartite connected dominating set verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : connectedDominatingSetBipartiteDec ∈ Cslib.Complexity.NP :=
  connectedDominatingSetBipartite_mem_NP

-- The isolated singleton needs no input edges or input colours.
private def singletonProof : Witness := ([], [(0, 1)], 2, [(0, 1)], 0, [(0, 0)])

example : verify (bitEncode (1, ([] : Rows), 1), bitEncode singletonProof) = true := by decide
example : verify (bitEncode (1, ([] : Rows), 0), bitEncode singletonProof) = false := by decide
example : verify ([true], bitEncode singletonProof) = false := by decide
example : verify (bitEncode (1, ([] : Rows), 1), [true]) = false := by decide

-- On the path 0–1–2 the middle vertex alone suffices. The endpoints together dominate but
-- do not induce a connected graph. A non-root vertex cannot cite a parent of equal rank.
private def pathTest (r : ℕ) (R : Rows) (V : Rows := star 3) : Bool :=
  accepts 3 [(0, 1), (1, 2)] 2 [(0, 1), (1, 0)] [(0, 1), (0, 1), (0, 1)] 4 V r R

example : pathTest 1 [(1, 0)] = true := by decide
example : pathTest 0 [(0, 0), (2, 1)] = false := by decide
example : pathTest 1 [(1, 0), (0, 0)] = false := by decide
example : pathTest 1 [(1, 0), (0, 1)] = true := by decide

-- Listing vertex 1 twice cannot hide that vertex 2 is not dominated by vertex 0.
example : pathTest 0 [(0, 0)] [(0, 3), (1, 3), (1, 3)] = false := by decide

-- An otherwise valid choice of a single vertex cannot rescue a triangle: the proposed
-- colours for vertex 0 disagree between the first and last edge.
example : accepts 3 [(0, 1), (1, 2), (2, 0)] 1 [(0, 1), (1, 0), (0, 1)]
    [(0, 1), (0, 1), (0, 1)] 4 (star 3) 0 [(0, 0)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
