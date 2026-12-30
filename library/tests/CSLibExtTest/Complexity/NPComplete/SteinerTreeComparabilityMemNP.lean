/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityMemNP

/-!
# Tests for membership in NP of STEINER TREE on comparability graphs

Checks the public membership theorem and runs the executable verifier directly on concrete
accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeComparabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

-- The public theorem has the expected signature.
example : steinerTreeComparabilityDec ∈ Cslib.Complexity.NP :=
  steinerTreeComparability_mem_NP

-- Accepting: 1 vertex, no edges, empty terminal set, `B = 1`.
private def emptyTermInst : SteinerTreeInstance := (1, [], [], 1)
private def emptyTermCert : Certificate := ([], [])

example : verify (emptyTermInst, emptyTermCert) = true := by decide

-- Accepting: single terminal `0` on `n = 4` vertices (isolated vertices `1, 2, 3`), `B = 1`.
private def oneTermInst : SteinerTreeInstance := (4, [], [0], 1)
private def oneTermCert : Certificate := ([], [])

example : verify (oneTermInst, oneTermCert) = true := by decide

-- Accepting: single unit-weight edge `(0, 1, 1)` on `n = 3` vertices (isolated vertex `2`),
-- terminals `[0, 1]`, `B = 1`.
private def singleEdgeInst : SteinerTreeInstance := (3, [(0, 1, 1)], [0, 1], 1)
private def singleEdgeCert : Certificate := ([(0, 1)], [(0, 1, 1)])

example : verify (singleEdgeInst, singleEdgeCert) = true := by decide

-- Accepting: the edge listed twice, which counts once towards the budget `B = 1`.
example : verify (singleEdgeInst, [(0, 1)], [(0, 1, 1), (0, 1, 1)]) = true := by decide

-- Rejecting: tree edge `(1, 0, 1)` that is not in the edge list as written.
example : verify (singleEdgeInst, [(0, 1)], [(1, 0, 1)]) = false := by decide

-- Rejecting: no arc for the only edge.
example : verify (singleEdgeInst, [], [(0, 1, 1)]) = false := by decide

-- Rejecting: arc `(0, 2)` that is not an edge.
example : verify (singleEdgeInst, [(0, 1), (0, 2)], [(0, 1, 1)]) = false := by decide

-- Rejecting: both directions of the only edge, which are not transitive.
example : verify (singleEdgeInst, [(0, 1), (1, 0)], [(0, 1, 1)]) = false := by decide

-- Rejecting: `n = 0` violates `0 < n`.
example : verify ((0, [], [], 1), emptyTermCert) = false := by decide

-- Rejecting: `B = 0` violates `0 < B`.
example : verify ((1, [], [], 0), emptyTermCert) = false := by decide

-- Rejecting: edge weight `2 ≠ 1`.
example : verify ((2, [(0, 1, 2)], [0, 1], 2), [(0, 1)], [(0, 1, 2)]) = false := by decide

-- Rejecting: duplicate terminal `[0, 0]` in `R`.
example : verify ((2, [(0, 1, 1)], [0, 0], 1), singleEdgeCert) = false := by decide

-- Rejecting: terminal `1` not connected (no tree edges on `[0, 1]`).
example : verify (singleEdgeInst, [(0, 1)], []) = false := by decide

-- Rejecting: self-loop `(0, 0, 1)` in `es`.
example : verify ((2, [(0, 0, 1)], [0], 1), [(0, 0)], []) = false := by decide

-- Rejecting: terminal `2` out of range for `n = 2`.
example : verify ((2, [], [2], 1), [], []) = false := by decide

-- Rejecting: malformed undecodable instance bitstring `[true]`.
example : steinerTreeComparabilityDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := by decide
  simp [steinerTreeComparabilityDec, h]

-- Multi-edge graphs: 2-edge Steiner path (accepting bipartite orientation, rejecting
-- non-transitive orientation, rejecting budget `B = 1`), duplicate undirected edge
-- `[(0, 1, 1), (1, 0, 1)]`, and 4-cycle `C_4`.
private def steinerPathInst : SteinerTreeInstance :=
  (3, [(0, 1, 1), (1, 2, 1)], [0, 2], 2)
private def steinerPathCert : Certificate :=
  ([(0, 1), (2, 1)], [(0, 1, 1), (1, 2, 1)])
private def badTransCert : Certificate :=
  ([(0, 1), (1, 2)], [(0, 1, 1), (1, 2, 1)])
private def c4Inst : SteinerTreeInstance :=
  (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)], [0, 2], 2)
private def c4Cert : Certificate :=
  ([(0, 1), (2, 1), (2, 3), (0, 3)], [(0, 1, 1), (1, 2, 1)])

example : verify (steinerPathInst, steinerPathCert) = true := by decide

example : verify (steinerPathInst, badTransCert) = false := by decide

example : verify ((3, [(0, 1, 1), (1, 2, 1)], [0, 2], 1), steinerPathCert) = false := by decide

example : verify ((2, [(0, 1, 1), (1, 0, 1)], [0, 1], 1), [(0, 1)], [(0, 1, 1)]) = false := by
  decide

example : verify (c4Inst, c4Cert) = true := by decide

example :
    verify ((4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)], [0, 2], 1), c4Cert) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.SteinerTreeComparabilityMemNP
