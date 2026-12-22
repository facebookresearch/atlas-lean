/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# MAXIMUM COMMON INDUCED SUBGRAPH NP membership tests

The tests run the certificate check on a common edge of a path and a triangle, on two failing
certificates for the same graphs (a matching that is not induced, and an endpoint of an edge that
is listed nowhere), and on two edgeless graphs with `2 ^ 20` vertices each, which a certificate
without matched pairs covers; they read the check on raw encodings, and they derive from NP
membership a reduction of MAXIMUM COMMON INDUCED SUBGRAPH to SAT.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumCommonInducedSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

-- The path `0 - 1 - 2` and the triangle on `0, 1, 2`, with the bound `2`.
private abbrev pathTriangle : MaximumCommonInducedSubgraphInstance :=
  (3, [(0, 1), (1, 2)], 3, [(0, 1), (1, 2), (2, 0)], 2)

-- The edge `0 - 1` of the path matched with the edge `0 - 1` of the triangle; the endpoint `2` is
-- listed on both sides, and `d = 3 - 2 = 1` on both sides.
private abbrev commonEdge : Certificate := (([0, 1], [2], 1), ([0, 1], [2], 1))

example : check pathTriangle commonEdge = true := by decide

-- The ends `0, 2` of the path are not adjacent, the vertices `0, 1` of the triangle are.
example : check pathTriangle (([0, 2], [1], 1), ([0, 1], [2], 1)) = false := by decide

-- The endpoint `2` of the edge `1 - 2` of the path is neither matched nor listed.
example : check pathTriangle (([0, 1], [], 1), ([0, 1], [2], 1)) = false := by decide

-- Two edgeless graphs on `2 ^ 20` vertices with the bound `2 ^ 20`: no vertex needs to be listed.
example : check (2 ^ 20, [], 2 ^ 20, [], 2 ^ 20) (([], [], 0), ([], [], 0)) = true := by decide

-- With the bound `2 ^ 20 + 1`, the sums `K + d = n` have no solution.
example : check (2 ^ 20, [], 2 ^ 20, [], 2 ^ 20 + 1) (([], [], 0), ([], [], 0)) = false := by
  decide

-- The raw check reads encoded instances and certificates.
example : checkRaw (bitEncode pathTriangle) (bitEncode commonEdge) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- SAT is NP-hard, so MAXIMUM COMMON INDUCED SUBGRAPH reduces to SAT.
example : Cslib.CookLevin.PolyManyOneRed maximumCommonInducedSubgraphDec Cslib.CookLevin.satDec :=
  Cslib.Complexity.CookLevin.Hardness.satDec_npHard _ maximumCommonInducedSubgraph_mem_NP

end CSLibExtTest.Complexity.NPComplete.MaximumCommonInducedSubgraphMemNP
