/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
meta import all CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity

/-!
# Tests for membership in NP of GRAPH K-COLORABILITY on dually chordal graphs

Checks the public membership theorem and runs the executable verifier directly on concrete
accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringDuallyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
open MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
open MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw (joined_iff orderingOK_iff)

-- The public theorem has the expected signature.
example : graphColoringDuallyChordalDec ∈ Cslib.Complexity.NP :=
  graphColoringDuallyChordal_mem_NP

-- Accepting: 1 vertex, no edges, `K = 1`.
private def singleVertInst : GraphColoringInstance := (1, [], 1)
private def emptyCert : Cert := ([], [])

example : verify (bitEncode singleVertInst, bitEncode emptyCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [singleVertInst, emptyCert, orderingOK_iff, joined_iff]

-- Accepting: edgeless graph with isolated vertices (`n = 5`, `es = []`, `K = 2`).
private def isoInst : GraphColoringInstance := (5, [], 2)

example : verify (bitEncode isoInst, bitEncode emptyCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [isoInst, emptyCert, orderingOK_iff, joined_iff]

-- Accepting: single edge `(0, 1)` on `n = 3` vertices (isolated vertex `2`), `K = 2`.
private def edgeIsoInst : GraphColoringInstance := (3, [(0, 1)], 2)
private def edgeIsoCert : Cert := ([(0, 1)], [(0, 0, 1, 1), (1, 1, 1, 1)])

example : verify (bitEncode edgeIsoInst, bitEncode edgeIsoCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [edgeIsoInst, edgeIsoCert, orderingOK_iff, joined_iff]

-- Accepting: triangle `K_3` with `K = 3` (vertex `2` is universal, hence maximum neighbour).
private def triInst : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], 3)
private def triCert : Cert :=
  ([(0, 1), (0, 2), (1, 2)], [(0, 0, 2, 2), (1, 1, 2, 2), (2, 2, 2, 2)])

example : verify (bitEncode triInst, bitEncode triCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [triInst, triCert, orderingOK_iff, joined_iff]

-- Rejecting: `K = 0` violates `0 < K`.
example : verify (bitEncode ((2, [], 0) : GraphColoringInstance),
    bitEncode emptyCert) = false := by
  decide

-- Rejecting: `K > n` (`K = 3` on `n = 2` vertices) violates `K ≤ n`.
example : verify (bitEncode ((2, [], 3) : GraphColoringInstance),
    bitEncode emptyCert) = false := by
  decide

-- Rejecting: invalid coloring assigning equal colors `(0, 0)` to adjacent endpoints.
example : verify (bitEncode edgeIsoInst,
    bitEncode (([(0, 0)], [(0, 0, 1, 1), (1, 1, 1, 1)]) : Cert)) = false := by
  decide

-- Rejecting: color `2` out of range for `K = 2`.
example : verify (bitEncode edgeIsoInst,
    bitEncode (([(0, 2)], [(0, 0, 1, 1), (1, 1, 1, 1)]) : Cert)) = false := by
  decide

-- Rejecting: missing edge endpoint in the maximum neighbourhood ordering rows.
example : verify (bitEncode edgeIsoInst,
    bitEncode (([(0, 1)], [(0, 0, 0, 0)]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  rintro ⟨_, _, _, hord⟩
  simp [edgeIsoInst, orderingOK_iff, joined_iff] at hord

-- Rejecting: invalid maximum neighbourhood ordering on a 4-cycle `C_4` (not dually chordal).
private def c4Inst : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)
private def c4BadCert : Cert :=
  ([(0, 1), (1, 0), (0, 1), (0, 1)],
    [(0, 0, 1, 1), (1, 1, 2, 2), (2, 2, 3, 3), (3, 3, 3, 3)])

example : verify (bitEncode c4Inst, bitEncode c4BadCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  rintro ⟨_, _, _, hord⟩
  simp [c4Inst, c4BadCert, orderingOK_iff, joined_iff] at hord

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]` in `es`.
example : verify (bitEncode ((2, [(0, 1), (0, 1)], 2) : GraphColoringInstance),
    bitEncode (([(0, 1), (0, 1)], [(0, 0, 1, 1), (1, 1, 1, 1)]) : Cert)) = false := by
  decide

-- Rejecting: self-loop `[(0, 0)]` in `es`.
example : verify (bitEncode ((2, [(0, 0)], 2) : GraphColoringInstance),
    bitEncode (([(0, 1)], [(0, 0, 0, 0)]) : Cert)) = false := by
  decide

-- Rejecting: malformed undecodable instance bitstring `[true]`.
example : verify ([true], bitEncode emptyCert) = false := by
  decide

-- Direct compiled evaluations of the executable bitstring verifier on the four accepting
-- certificates and on concrete rejecting certificates (including the non-dually-chordal `C_4`).
#guard verify (bitEncode ((1, [], 1) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = true
#guard verify (bitEncode ((5, [], 2) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = true
#guard verify (bitEncode ((3, [(0, 1)], 2) : GraphColoringInstance),
    bitEncode (([(0, 1)], [(0, 0, 1, 1), (1, 1, 1, 1)]) : Cert)) = true
#guard verify (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 3) : GraphColoringInstance),
    bitEncode (([(0, 1), (0, 2), (1, 2)],
      [(0, 0, 2, 2), (1, 1, 2, 2), (2, 2, 2, 2)]) : Cert)) = true
#guard verify (bitEncode ((3, [(0, 1)], 2) : GraphColoringInstance),
    bitEncode (([(0, 1)], [(0, 0, 0, 0)]) : Cert)) = false
#guard verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : GraphColoringInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1), (0, 1)],
      [(0, 0, 1, 1), (1, 1, 2, 2), (2, 2, 3, 3), (3, 3, 3, 3)]) : Cert)) = false

end CSLibExtTest.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
