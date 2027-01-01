/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP

/-!
# Tests for membership in NP of FEEDBACK VERTEX SET on comparability graphs

Checks the public membership theorem and runs the private check on decoded instances and
concrete accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

-- The public theorem has the expected signature.
example : feedbackVertexSetComparabilityDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetComparability_mem_NP

-- Accepting certificate for the empty graph (`n = 0`, `es = []`, `K = 0`).
private def emptyInst : FeedbackVertexSetInstance := (0, [], 0)
private def emptyCert : Cert := ([], [], [])

example : check (emptyInst, emptyCert) = true := by decide

-- Accepting certificate for an edgeless graph with isolated vertices (`n = 5`, `es = []`, `K = 0`).
private def isoInst : FeedbackVertexSetInstance := (5, [], 0)

example : check (isoInst, emptyCert) = true := by decide

-- Accepting certificate for a single edge `(0, 1)` on `n = 3` vertices with isolated vertex `2`
-- and `K = 0`: transitive orientation `[(0, 1)]`, empty deletion set, peeling `0` before `1`.
private def edgeIsoInst : FeedbackVertexSetInstance := (3, [(0, 1)], 0)
private def edgeIsoCert : Cert :=
  ([(0, 1)], [], [(0, 0, 1), (1, 1, 3)])

example : check (edgeIsoInst, edgeIsoCert) = true := by decide

-- Accepting certificate for a triangle `K_3` with `K = 1`: transitive orientation `0 < 1 < 2`,
-- delete vertex `0`, leaving edge `(1, 2)` peeled as `1` before `2`.
private def triInst : FeedbackVertexSetInstance := (3, [(0, 1), (0, 2), (1, 2)], 1)
private def triCert : Cert :=
  ([(0, 1), (0, 2), (1, 2)], [0], [(1, 0, 2), (2, 1, 3)])

example : check (triInst, triCert) = true := by decide

-- Rejecting: non-transitive orientation `0 -> 1 -> 2` on a 2-edge path (missing edge `(0, 2)`).
private def pathInst : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2)], 0)
private def nonTransCert : Cert :=
  ([(0, 1), (1, 2)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3)])

example : check (pathInst, nonTransCert) = false := by decide

-- Rejecting: `del` exceeds `K = 0` on `K_3`.
example : check ((3, [(0, 1), (0, 2), (1, 2)], 0), triCert) = false := by decide

-- Rejecting: surviving edge `(0, 1)` with invalid peeling rank (`t(0) = 1 > t(1) = 0`).
private def badRankCert : Cert :=
  ([(0, 1)], [], [(0, 1, 1), (1, 0, 2)])

example : check ((2, [(0, 1)], 0), badRankCert) = false := by decide

-- Rejecting: deleted vertex `2`, out of range for `n = 2`, is no end of the edge `(0, 1)`.
example : check ((2, [(0, 1)], 1), ([(0, 1)], [2], [])) = false := by decide

-- Rejecting: contradictory orientation containing both `(0, 1)` and `(1, 0)`.
private def bothDirCert : Cert :=
  ([(0, 1), (1, 0)], [0], [])

example : check ((2, [(0, 1)], 1), bothDirCert) = false := by decide

-- With two peeling rows for vertex `0`, only the first one counts: the ranks `0` and `1` are
-- accepted, the ranks `2` and `1` are rejected.
example : check (edgeIsoInst, ([(0, 1)], [], [(0, 0, 1), (0, 2, 1), (1, 1, 3)])) = true := by
  decide

example : check (edgeIsoInst, ([(0, 1)], [], [(0, 2, 1), (0, 0, 1), (1, 1, 3)])) = false := by
  decide

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]` in the instance.
example : check ((2, [(0, 1), (0, 1)], 1), ([(0, 1)], [0], [])) = false := by decide

-- Rejecting: reverse edge pair `[(0, 1), (1, 0)]` in the instance.
example : check ((2, [(0, 1), (1, 0)], 1), ([(0, 1), (1, 0)], [0], [])) = false := by decide

-- Rejecting: self-loop `[(0, 0)]` in the instance.
example : check ((2, [(0, 0)], 1), ([(0, 0)], [0], [])) = false := by decide

-- Larger graphs: cyclic orientation on `K_3`, unbroken triangle on `K_3`, and 4-cycle `C_4`
-- (accept / reject).
private def cyclicDirCert : Cert :=
  ([(0, 1), (1, 2), (2, 0)], [0], [(1, 0, 2), (2, 1, 3)])
private def badPeelTriCert : Cert :=
  ([(0, 1), (0, 2), (1, 2)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3)])
private def c4Inst : FeedbackVertexSetInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1)
private def c4Cert : Cert :=
  ([(0, 1), (0, 3), (2, 1), (2, 3)], [0], [(1, 0, 2), (2, 1, 3), (3, 2, 4)])
private def c4BadCert : Cert :=
  ([(0, 1), (0, 3), (2, 1), (2, 3)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3), (3, 3, 4)])

example : check (triInst, cyclicDirCert) = false := by decide

example : check ((3, [(0, 1), (0, 2), (1, 2)], 0), badPeelTriCert) = false := by decide

example : check (c4Inst, c4Cert) = true := by decide

example : check (c4Inst, c4BadCert) = false := by decide

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP
