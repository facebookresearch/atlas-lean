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
open MetaMathlibExt.Complexity.NPComplete.BanksWinner (nodupRaw nodupRaw_nat)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame_delimit afterFrame_delimit)

-- The public theorem has the expected signature.
example : steinerTreeComparabilityDec ∈ Cslib.Complexity.NP :=
  steinerTreeComparability_mem_NP

private theorem nodup_step (i : SteinerTreeInstance) (c : Cert) :
    nodupRaw true
        (Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame
          (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
            (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
              (Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame
                (delimit (bitEncode i) ++ bitEncode c))))) =
      decide i.2.2.1.Nodup := by
  have hR : Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame
      (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
        (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
          (Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame
            (delimit (bitEncode i) ++ bitEncode c)))) = bitEncode i.2.2.1 := by
    rcases i with ⟨n, es, R, B⟩
    rw [firstFrame_delimit]
    change Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame
      (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
        (Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame
          (delimit (bitEncode n) ++
            (delimit (bitEncode es) ++ (delimit (bitEncode R) ++ bitEncode B))))) = bitEncode R
    rw [afterFrame_delimit, afterFrame_delimit, firstFrame_delimit]
  rw [hR, nodupRaw_nat (bitDecode_bitEncode _)]

-- Accepting: 1 vertex, no edges, empty terminal set, `B = 1`.
private def emptyTermInst : SteinerTreeInstance := (1, [], [], 1)
private def emptyTermCert : Cert := ((0, []), [])

example : verify (bitEncode emptyTermInst, bitEncode emptyTermCert) = true := by
  unfold verify verifyRaw
  rw [nodup_step]
  decide

-- Accepting: single terminal `0` on `n = 4` vertices (isolated vertices `1, 2, 3`), `B = 1`.
private def oneTermInst : SteinerTreeInstance := (4, [], [0], 1)
private def oneTermCert : Cert := ((0, []), [])

example : verify (bitEncode oneTermInst, bitEncode oneTermCert) = true := by
  unfold verify verifyRaw
  rw [nodup_step]
  decide

-- Accepting: single unit-weight edge `(0, 1, 1)` on `n = 3` vertices (isolated vertex `2`),
-- terminals `[0, 1]`, `B = 1`.
private def singleEdgeInst : SteinerTreeInstance := (3, [(0, 1, 1)], [0, 1], 1)
private def singleEdgeCert : Cert := ((1, [(0, false)]), [(1, 0, 1)])

example : verify (bitEncode singleEdgeInst, bitEncode singleEdgeCert) = true := by
  unfold verify verifyRaw
  rw [nodup_step]
  decide

-- Rejecting: tree edge with depth `0` (`(1, 0, 0)` violates `0 < d`).
example : verify (bitEncode singleEdgeInst,
    bitEncode (((1, [(0, false)]), [(1, 0, 0)]) : Cert)) = false := by
  decide

-- Rejecting: tree has 2 rows exceeding budget `B = 1` on a 1-edge instance.
example : verify (bitEncode singleEdgeInst,
    bitEncode (((1, [(0, false)]), [(1, 0, 1), (1, 0, 1)]) : Cert)) = false := by
  decide

-- Rejecting: wrong edge-count header `mE = 0` on a 1-edge instance.
example : verify (bitEncode singleEdgeInst,
    bitEncode (((0, [(0, false)]), [(1, 0, 1)]) : Cert)) = false := by
  decide

-- Rejecting: `n = 0` violates `0 < n`.
example : verify (bitEncode ((0, [], [], 1) : SteinerTreeInstance),
    bitEncode emptyTermCert) = false := by
  decide

-- Rejecting: `B = 0` violates `0 < B`.
example : verify (bitEncode ((1, [], [], 0) : SteinerTreeInstance),
    bitEncode emptyTermCert) = false := by
  decide

-- Rejecting: edge weight `2 ≠ 1`.
example : verify (bitEncode ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance),
    bitEncode singleEdgeCert) = false := by
  decide

-- Rejecting: duplicate terminal `[0, 0]` in `R` (caught by `BanksWinner.nodupRaw`).
example : verify (bitEncode ((2, [(0, 1, 1)], [0, 0], 1) : SteinerTreeInstance),
    bitEncode singleEdgeCert) = false := by
  unfold verify verifyRaw
  rw [nodup_step]
  decide

-- Rejecting: missing terminal `1` in `tree` (empty tree on `[0, 1]`).
example : verify (bitEncode singleEdgeInst,
    bitEncode (((1, [(0, false)]), []) : Cert)) = false := by
  decide

-- Rejecting: self-loop `(0, 0, 1)` in `es`.
example : verify (bitEncode ((2, [(0, 0, 1)], [0], 1) : SteinerTreeInstance),
    bitEncode (((1, [(0, false)]), []) : Cert)) = false := by
  decide

-- Rejecting: terminal `2` out of range for `n = 2`.
example : verify (bitEncode ((2, [], [2], 1) : SteinerTreeInstance),
    bitEncode (((0, []), []) : Cert)) = false := by
  decide

-- Rejecting: malformed undecodable instance bitstring `[true]`.
example : verify ([true], bitEncode emptyTermCert) = false := by
  decide

-- Multi-edge graphs checked via `verify_decoded_iff`:
-- 2-edge Steiner path (accepting bipartite orientation, rejecting non-transitive orientation,
-- rejecting budget `B = 1`), duplicate undirected edge `[(0, 1, 1), (1, 0, 1)]`, and 4-cycle `C_4`.
private def steinerPathInst : SteinerTreeInstance :=
  (3, [(0, 1, 1), (1, 2, 1)], [0, 2], 2)
private def steinerPathCert : Cert :=
  ((2, [(0, false), (1, true)]), [(1, 0, 1), (2, 1, 2)])
private def badTransCert : Cert :=
  ((2, [(0, false), (1, false)]), [(1, 0, 1), (2, 1, 2)])
private def c4Inst : SteinerTreeInstance :=
  (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)], [0, 2], 2)
private def c4Cert : Cert :=
  ((4, [(0, false), (1, true), (2, false), (3, false)]), [(1, 0, 1), (2, 1, 2)])

example : verify (bitEncode steinerPathInst, bitEncode steinerPathCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [steinerPathInst, steinerPathCert, sameUndir, arcSrc, arcDst, isEdgeOf]

example : verify (bitEncode steinerPathInst, bitEncode badTransCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [steinerPathInst, badTransCert, sameUndir, arcSrc, arcDst, isEdgeOf]

example : verify (bitEncode ((3, [(0, 1, 1), (1, 2, 1)], [0, 2], 1) : SteinerTreeInstance),
    bitEncode steinerPathCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [steinerPathCert, sameUndir, arcSrc, arcDst, isEdgeOf]

example : verify (bitEncode ((2, [(0, 1, 1), (1, 0, 1)], [0, 1], 1) : SteinerTreeInstance),
    bitEncode (((2, [(0, false), (1, true)]), [(1, 0, 1)]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [sameUndir, arcSrc, arcDst, isEdgeOf]

example : verify (bitEncode c4Inst, bitEncode c4Cert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [c4Inst, c4Cert, sameUndir, arcSrc, arcDst, isEdgeOf]

example : verify (bitEncode ((4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)], [0, 2], 1) :
    SteinerTreeInstance), bitEncode c4Cert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [c4Cert, sameUndir, arcSrc, arcDst, isEdgeOf]

end CSLibExtTest.Complexity.NPComplete.SteinerTreeComparabilityMemNP
