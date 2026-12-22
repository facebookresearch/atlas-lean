/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DisjointConnectingPathsMemNP

/-!
# Checks for the DISJOINT CONNECTING PATHS verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open MetaMathlibExt.BitstringEncoding

-- The first path uses both orientations of listed edges. Vertex 2 is internal to it.
private abbrev fork : DisjointConnectingPathsInstance :=
  (5, [(2, 0), (2, 1), (3, 2), (2, 4), (3, 4)], [(0, 1), (3, 4)])

-- Decode canonical inputs by the correctness theorem before reducing the finite checks.
private theorem verify_encode (i : DisjointConnectingPathsInstance) (C : List (List ℕ)) :
    verify (bitEncode i, bitEncode C) = check i C := by
  simp [verify, raw_eq (bitDecode_bitEncode i) (bitDecode_bitEncode C)]

example : verify (bitEncode fork, bitEncode ([[0, 2, 1], [3, 4]] : List (List ℕ))) = true := by
  rw [verify_encode]
  decide

-- Both walks connect their endpoints, but both use vertex 2.
example : verify (bitEncode fork, bitEncode ([[0, 2, 1], [3, 2, 4]] : List (List ℕ))) = false := by
  rw [verify_encode]
  decide

-- The two encodings of vertex 2 give different frames for the same edge (0, 2).
private def shortEdge : List Bool := delimit (delimit [] ++ [false])

private def fullEdge : List Bool := delimit (bitEncode ((0, 2) : ℕ × ℕ))

example : shortEdge ≠ fullEdge ∧ distinctBy ends shortEdge = true ∧
    distinctBy ends (shortEdge ++ fullEdge) = false := by decide

example : verify ([true], []) = false := by decide

example : disjointConnectingPathsDec ∈ Cslib.Complexity.NP := disjointConnectingPaths_mem_NP

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
