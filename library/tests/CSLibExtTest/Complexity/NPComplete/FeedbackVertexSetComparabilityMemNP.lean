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

Checks the public membership theorem and runs the executable verifier directly on concrete
accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

-- The public theorem has the expected signature.
example : feedbackVertexSetComparabilityDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetComparability_mem_NP

-- Accepting certificate for the empty graph (`n = 0`, `es = []`, `K = 0`).
private def emptyInst : FeedbackVertexSetInstance := (0, [], 0)
private def emptyCert : Cert := ([], [], [])

example : verify (bitEncode emptyInst, bitEncode emptyCert) = true := by
  decide

-- Accepting certificate for an edgeless graph with isolated vertices (`n = 5`, `es = []`, `K = 0`).
private def isoInst : FeedbackVertexSetInstance := (5, [], 0)

example : verify (bitEncode isoInst, bitEncode emptyCert) = true := by
  decide

-- Accepting certificate for a single edge `(0, 1)` on `n = 3` vertices with isolated vertex `2`
-- and `K = 0`: transitive orientation `[(0, 1)]`, empty deletion set, peeling `0` before `1`.
private def edgeIsoInst : FeedbackVertexSetInstance := (3, [(0, 1)], 0)
private def edgeIsoCert : Cert :=
  ([(0, 1)], [], [(0, 0, 1), (1, 1, 3)])

example : verify (bitEncode edgeIsoInst, bitEncode edgeIsoCert) = true := by
  decide

-- Accepting certificate for a triangle `K_3` with `K = 1`: transitive orientation `0 < 1 < 2`,
-- delete vertex `0`, leaving edge `(1, 2)` peeled as `1` before `2`.
private def triInst : FeedbackVertexSetInstance := (3, [(0, 1), (0, 2), (1, 2)], 1)
private def triCert : Cert :=
  ([(0, 1), (0, 2), (1, 2)], [0], [(1, 0, 2), (2, 1, 3)])

example : verify (bitEncode triInst, bitEncode triCert) = true := by
  decide

-- Rejecting: non-transitive orientation `0 -> 1 -> 2` on a 2-edge path (missing edge `(0, 2)`).
private def pathInst : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2)], 0)
private def nonTransCert : Cert :=
  ([(0, 1), (1, 2)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3)])

example : verify (bitEncode pathInst, bitEncode nonTransCert) = false := by
  decide

-- Rejecting: `del` exceeds `K = 0` on `K_3`.
example : verify (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 0) : FeedbackVertexSetInstance),
    bitEncode triCert) = false := by
  decide

-- Rejecting: surviving edge `(0, 1)` with invalid peeling rank (`t(0) = 1 > t(1) = 0`).
private def badRankCert : Cert :=
  ([(0, 1)], [], [(0, 1, 1), (1, 0, 2)])

example : verify (bitEncode ((2, [(0, 1)], 0) : FeedbackVertexSetInstance),
    bitEncode badRankCert) = false := by
  decide

-- Rejecting: deleted vertex `2` out of range for `n = 2`.
example : verify (bitEncode ((2, [(0, 1)], 1) : FeedbackVertexSetInstance),
    bitEncode (([(0, 1)], [2], []) : Cert)) = false := by
  decide

-- Rejecting: contradictory orientation containing both `(0, 1)` and `(1, 0)`.
private def bothDirCert : Cert :=
  ([(0, 1), (1, 0)], [0], [])

example : verify (bitEncode ((2, [(0, 1)], 1) : FeedbackVertexSetInstance),
    bitEncode bothDirCert) = false := by
  decide

-- Rejecting: inconsistent peeling records giving vertex `0` two different ranks.
private def badConsistCert : Cert :=
  ([(0, 1)], [], [(0, 0, 1), (0, 2, 1), (1, 1, 3)])

example : verify (bitEncode edgeIsoInst, bitEncode badConsistCert) = false := by
  decide

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]` in the instance.
example : verify (bitEncode ((2, [(0, 1), (0, 1)], 1) : FeedbackVertexSetInstance),
    bitEncode (([(0, 1)], [0], []) : Cert)) = false := by
  decide

-- Rejecting: reverse edge pair `[(0, 1), (1, 0)]` in the instance.
example : verify (bitEncode ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetInstance),
    bitEncode (([(0, 1), (1, 0)], [0], []) : Cert)) = false := by
  decide

-- Rejecting: self-loop `[(0, 0)]` in the instance.
example : verify (bitEncode ((2, [(0, 0)], 1) : FeedbackVertexSetInstance),
    bitEncode (([(0, 0)], [0], []) : Cert)) = false := by
  decide

-- Rejecting: malformed undecodable instance bitstring `[true]`.
example : verify ([true], bitEncode emptyCert) = false := by
  decide

-- Larger graphs checked via `verify_decoded_iff` + `decide`:
-- cyclic orientation on `K_3`, unbroken triangle on `K_3`, and 4-cycle `C_4` (accept / reject).
private def cyclicDirCert : Cert :=
  ([(0, 1), (1, 2), (2, 0)], [0], [(1, 0, 2), (2, 1, 3)])
private def badPeelTriCert : Cert :=
  ([(0, 1), (0, 2), (1, 2)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3)])
private def c4Inst : FeedbackVertexSetInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1)
private def c4Cert : Cert :=
  ([(0, 1), (0, 3), (2, 1), (2, 3)], [0], [(1, 0, 2), (2, 1, 3), (3, 2, 4)])
private def c4BadCert : Cert :=
  ([(0, 1), (0, 3), (2, 1), (2, 3)], [], [(0, 0, 1), (1, 1, 2), (2, 2, 3), (3, 3, 4)])

example : verify (bitEncode triInst, bitEncode cyclicDirCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [triInst, cyclicDirCert, arcLt]

example : verify (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 0) : FeedbackVertexSetInstance),
    bitEncode badPeelTriCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [badPeelTriCert, arcLt]

example : verify (bitEncode c4Inst, bitEncode c4Cert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [c4Inst, c4Cert, arcLt]

example : verify (bitEncode c4Inst, bitEncode c4BadCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [c4Inst, c4BadCert, arcLt]

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP
