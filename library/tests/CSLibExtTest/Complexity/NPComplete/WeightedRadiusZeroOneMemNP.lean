/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneMemNP

/-!
# Tests for the weighted radius verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.WeightedRadiusZeroOneMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter (WeightedDiameterInstance)
open MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

-- Reorder the edges to put the zero on the middle edge. From vertex 1 the two unit
-- edges go to 0 and 3, the latter after the zero edge. The first is traversed backwards.
private def path : WeightedDiameterInstance := (4, [(0, 1), (1, 2), (2, 3)], [1, 1, 0], 1)

private def witness : Certificate :=
  ([(0, 1), (1, 2), (2, 3)], [(0, 1), (2, 3), (1, 2)], 1, [(0, 5), (1, 0), (2, 1), (3, 6)])

example : verify (bitEncode path, bitEncode witness) = true := by
  simp only [verify, bitDecode_bitEncode, raw_eq (bitDecode_bitEncode path)
    (bitDecode_bitEncode witness)]
  decide

-- The same ranks do not work with the input order: the middle edge now costs one.
example : check path (witness.1, path.2.1, 1, witness.2.2.2) = false := by decide

-- Two unit steps from the proposed centre cannot be justified by increasing ranks alone.
example : check (3, [(0, 1), (1, 2)], [1, 1], 1)
    ([(0, 1), (1, 2)], [(0, 1), (1, 2)], 0, [(0, 0), (1, 4), (2, 5)]) = false := by decide

-- Equal ranks cannot use a zero edge to certify one another in a disconnected component.
example : check (3, [(1, 2)], [0], 1)
    ([(1, 2)], [(1, 2)], 0, [(0, 0), (1, 1), (2, 1)]) = false := by decide

-- Empty and one-vertex graphs differ on the existence of a centre.
example : check (0, [], [], 1) ([], [], 0, []) = false := by decide
example : check (1, [], [], 1) ([], [], 0, [(0, 0)]) = true := by decide

example : verify (bitEncode path, [true]) = false := by decide
example : weightedRadiusZeroOneDec ∈ Cslib.Complexity.NP := weightedRadiusZeroOne_mem_NP

end CSLibExtTest.Complexity.NPComplete.WeightedRadiusZeroOneMemNP
