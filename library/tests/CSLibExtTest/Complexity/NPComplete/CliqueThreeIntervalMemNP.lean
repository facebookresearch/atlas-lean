/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueThreeIntervalMemNP

/-!
# Tests for membership in NP of CLIQUE on 3-interval graphs

Checks the public membership theorem and runs the executable verifier directly on concrete
accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueThreeIntervalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

-- The public theorem has the expected signature.
example : cliqueThreeIntervalDec ∈ Cslib.Complexity.NP :=
  cliqueThreeInterval_mem_NP

-- Accepting certificate for an edgeless graph with isolated vertices (`n = 5`, `es = []`, `K = 1`):
-- the model is empty and the clique picks vertex `0`.
private def isoInst : CliqueThreeIntervalInstance := (5, [], 1)
private def isoCert : Cert := ([], [0], [])

example : verify (bitEncode isoInst, bitEncode isoCert) = true := by
  decide

-- Accepting certificate for a single edge `(0, 1)` on `n = 2` vertices (`K = 2`).
private def edgeInst : CliqueThreeIntervalInstance := (2, [(0, 1)], 2)
private def edgeCert : Cert :=
  ([(0, 1)],
   [0, 1],
   [(0, ((0, 0), (0, 0), (0, 0))),
    (1, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeInst, bitEncode edgeCert) = true := by
  decide

-- Accepting certificate for a single edge `(0, 1)` on `n = 3` vertices with isolated vertex `2`
-- (`K = 2`): only the active endpoints `0` and `1` appear in the model.
private def edgeIsoInst : CliqueThreeIntervalInstance := (3, [(0, 1)], 2)

example : verify (bitEncode edgeIsoInst, bitEncode edgeCert) = true := by
  decide

-- Rejecting: model omits active endpoint `1` of edge `(0, 1)`.
private def missingEndpointCert : Cert :=
  ([(0, 1)], [0, 1], [(0, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeInst, bitEncode missingEndpointCert) = false := by
  decide

-- Rejecting: model contains an inverted interval `(1, 0)` (`l > r`).
private def invertedIntervalCert : Cert :=
  ([(0, 1)],
   [0, 1],
   [(0, ((1, 0), (0, 0), (0, 0))),
    (1, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeInst, bitEncode invertedIntervalCert) = false := by
  decide

-- Rejecting: model assigns disjoint intervals to adjacent vertices `0` and `1`.
private def disjointEdgeCert : Cert :=
  ([(0, 1)],
   [0, 1],
   [(0, ((0, 0), (0, 0), (0, 0))),
    (1, ((1, 1), (1, 1), (1, 1)))])

example : verify (bitEncode edgeInst, bitEncode disjointEdgeCert) = false := by
  decide

-- Rejecting: model assigns intersecting intervals to non-edge `(1, 2)` in `(3, [(0, 1)], 2)`.
private def falseNonEdgeCert : Cert :=
  ([(0, 1)],
   [0, 1],
   [(0, ((0, 0), (0, 0), (0, 0))),
    (1, ((0, 0), (0, 0), (0, 0))),
    (2, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeIsoInst, bitEncode falseNonEdgeCert) = false := by
  decide

-- Rejecting: candidate clique `[0, 2]` in `(3, [(0, 1)], 2)` has no edge between `0` and `2`.
private def nonCliqueCert : Cert :=
  ([(0, 1)],
   [0, 2],
   [(0, ((0, 0), (0, 0), (0, 0))),
    (1, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeIsoInst, bitEncode nonCliqueCert) = false := by
  decide

-- Rejecting: duplicate vertex `[0, 0]` fails strict monotonicity of the clique.
private def dupCliqueCert : Cert :=
  ([(0, 1)],
   [0, 0],
   [(0, ((0, 0), (0, 0), (0, 0))),
    (1, ((0, 0), (0, 0), (0, 0)))])

example : verify (bitEncode edgeInst, bitEncode dupCliqueCert) = false := by
  decide

-- Rejecting: instance with `K = 0` is rejected.
example : verify (bitEncode ((3, [], 0) : CliqueThreeIntervalInstance), bitEncode isoCert) =
    false := by
  decide

-- Rejecting: instance with `K > n` is rejected.
example : verify (bitEncode ((2, [(0, 1)], 3) : CliqueThreeIntervalInstance),
    bitEncode edgeCert) = false := by
  decide

-- Rejecting: instance with a duplicate edge `[(0, 1), (0, 1)]` is rejected.
example : verify (bitEncode ((2, [(0, 1), (0, 1)], 2) : CliqueThreeIntervalInstance),
    bitEncode edgeCert) = false := by
  decide

-- Rejecting: malformed undecodable instance bitstring `[true]` is rejected.
example : verify ([true], bitEncode isoCert) = false := by
  decide

-- Larger multi-component 3-interval graph (`{(0, 1), (2, 3)}` with `K = 2`): accepted with
-- disjoint component intervals and rejected when a non-edge intersects.
private def matchInst : CliqueThreeIntervalInstance := (4, [(0, 1), (2, 3)], 2)
private def matchCert : Cert :=
  ([(0, 1), (2, 3)],
   [2, 3],
   [(0, ((0, 1), (0, 1), (0, 1))),
    (1, ((1, 2), (1, 2), (1, 2))),
    (2, ((3, 4), (3, 4), (3, 4))),
    (3, ((4, 5), (4, 5), (4, 5)))])
private def badMatchCert : Cert :=
  ([(0, 1), (2, 3)],
   [0, 1],
   [(0, ((0, 1), (0, 1), (0, 1))),
    (1, ((1, 3), (1, 3), (1, 3))),
    (2, ((3, 4), (3, 4), (3, 4))),
    (3, ((4, 5), (4, 5), (4, 5)))])

example : verify (bitEncode matchInst, bitEncode matchCert) = true := by
  rw [verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode matchInst, bitEncode badMatchCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_decoded_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.CliqueThreeIntervalMemNP
