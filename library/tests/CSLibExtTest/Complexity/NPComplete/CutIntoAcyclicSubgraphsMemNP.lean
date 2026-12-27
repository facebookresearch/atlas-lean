/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphsMemNP

/-!
# Tests for CUT INTO ACYCLIC SUBGRAPHS membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.CutIntoAcyclicSubgraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs

example : cutIntoAcyclicSubgraphsDec ∈ Cslib.Complexity.NP := cutIntoAcyclicSubgraphs_mem_NP

-- A monochromatic path needs a strict increase on both arcs, even with many isolated vertices.
private def path : CutIntoAcyclicSubgraphsInstance := (2 ^ 40, [(0, 1), (1, 2)])

example : verify (bitEncode path, bitEncode (([], [[1, 2], [2]]) : Certificate)) = true := by
  rw [verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check path ([], [[1, 2]]) = false := by decide

-- Opposite arcs are allowed. Separating their endpoints by colour works; giving one set
-- for each direction fails the inclusion check when the endpoints have the same colour.
private def digon : CutIntoAcyclicSubgraphsInstance := (2, [(0, 1), (1, 0)])

example : check digon ([0], []) = true := by decide

example : verify (bitEncode digon, bitEncode (([], [[0], [1]]) : Certificate)) = false := by
  rw [verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check (0, []) ([], []) = true := by decide
example : check (2, [(0, 1), (0, 1)]) ([0], []) = false := by decide
example : check (1, [(0, 1)]) ([0], []) = false := by decide
example : verify ([], bitEncode (([], []) : Certificate)) = false := by decide
example : verify (bitEncode digon, []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.CutIntoAcyclicSubgraphsMemNP
