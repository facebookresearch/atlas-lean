/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionMemNP

/-!
# Tests for comparability graph dimension certificates
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : comparabilityGraphDimensionRecognitionDec 3 ∈ Cslib.Complexity.NP :=
  comparabilityGraphDimensionRecognition_mem_NP 3 le_rfl

private def check (i : ComparabilityGraphDimensionRecognitionInstance) (c : Certificate) :=
  verify 3 (bitEncode i, bitEncode c)

-- No rows for isolated vertices, even with a large binary vertex count.
example : check (2 ^ 40, []) ([], []) = true := by decide

-- The endpoints of the path are incomparable; the central vertex follows both.
example : check (4, [(0, 1), (1, 2)]) ([(0, 1), (1, 2)],
    [(0, [0, 1, 0]), (1, [2, 2, 2]), (2, [1, 0, 1])]) = true := by decide

-- These ranks would force the missing edge (0, 2).
example : check (3, [(0, 1), (1, 2)]) ([(0, 1), (1, 2)],
    [(0, [0, 0, 0]), (1, [1, 1, 1]), (2, [2, 2, 2])]) = false := by decide

-- A missing row or a short row.
example : check (2, [(0, 1)]) ([(0, 1)], [(0, [0, 0, 0])]) = false := by decide
example : check (2, [(0, 1)]) ([(0, 1)],
    [(0, [0, 0]), (1, [1, 1])]) = false := by decide

-- A tie is forbidden even between incomparable vertices.
example : check (3, [(0, 1), (1, 2)]) ([(0, 1), (1, 2)],
    [(0, [0, 1, 0]), (1, [2, 2, 2]), (2, [1, 0, 0])]) = false := by decide

-- A malformed edge list and an undecodable instance.
example : check (1, [(0, 1)]) ([(0, 1)],
    [(0, [0, 0, 0]), (1, [1, 1, 1])]) = false := by decide
example : verify 3 ([true], bitEncode (([], []) : Certificate)) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition
