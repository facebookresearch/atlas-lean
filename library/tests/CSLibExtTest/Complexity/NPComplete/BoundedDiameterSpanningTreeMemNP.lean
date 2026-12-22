/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP

/-!
# Tests of the bounded-diameter spanning tree certificate

The three-vertex path uses both orientations of parent edges. In addition to the two bounds,
exercise the suffix sums, distance table coverage, the one-vertex case and decoding failures.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree

private def path (d b : ℕ) : BoundedDiameterSpanningTreeInstance :=
  (3, [(0, 1, 5), (2, 1, 8)], d, b)

private def witness : Cert :=
  ([(0, 1), (2, 1)], [(0, 1), (2, 1)], [(13, 0, 1, 5), (8, 2, 1, 8)],
    [(0, 0, 0, 0), (0, 1, 1, 0), (0, 2, 2, 1),
     (1, 0, 1, 1), (1, 1, 0, 1), (1, 2, 1, 1),
     (2, 0, 2, 1), (2, 1, 1, 2), (2, 2, 0, 2)])

example : verify (bitEncode (path 2 13), bitEncode witness) = true := by
  simp only [verify, bitDecode_bitEncode, raw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check (path 1 13) witness = false := by decide
example : check (path 2 12) witness = false := by decide

-- A forged suffix sum would fit under the budget but does not add up.
example : check (path 2 12) (witness.1, witness.2.1, [(12, 0, 1, 5), (8, 2, 1, 8)],
    witness.2.2.2) = false := by decide

-- Every supplied row is a root, but the table omits pairs.
example : check (path 2 13) (witness.1, witness.2.1, witness.2.2.1, [(0, 0, 0, 0)]) = false := by
  decide

example : check (1, [], 1, 1) ([], [], [], [(0, 0, 0, 0)]) = true := by decide
example : verify ([true], bitEncode witness) = false := by decide
example : verify (bitEncode (path 2 13), [true]) = false := by decide

example : boundedDiameterSpanningTreeDec ∈ Cslib.Complexity.NP :=
  boundedDiameterSpanningTree_mem_NP

end CSLibExtTest.Complexity.NPComplete.BoundedDiameterSpanningTreeMemNP
