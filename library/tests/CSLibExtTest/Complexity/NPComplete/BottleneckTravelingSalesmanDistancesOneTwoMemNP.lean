/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP

/-!
# Tests for the bottleneck tour verifier with distances 1 and 2
-/

namespace CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman
  (BottleneckTravelingSalesmanInstance)
open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo

example : bottleneckTravelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP :=
  bottleneckTravelingSalesmanDistancesOneTwo_mem_NP

-- A one-city tour uses its diagonal entry, but zero cities are not allowed.
example : verify (bitEncode ((1, [[0]], 1) : BottleneckTravelingSalesmanInstance),
    bitEncode ([0] : List ℕ)) = true := by decide

example : verify (bitEncode ((0, [], 1) : BottleneckTravelingSalesmanInstance), []) = false := by
  decide

-- The return edge alone exceeds the smaller bound.
private def triangle (k : ℕ) : BottleneckTravelingSalesmanInstance :=
  (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], k)

example : verify (bitEncode (triangle 1), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify (bitEncode (triangle 2), bitEncode ([2, 1, 0] : List ℕ)) = true := by
  decide +kernel

-- A certificate cannot pass two different codes for city 2 off as distinct cities.
example : permutation (bitEncode (3 : ℕ))
    (delimit [] ++ delimit [false] ++ delimit [false, true]) = false := by decide

-- Conversely the instance's bound need not use the canonical code for 2.
example : verify (delimit (bitEncode (1 : ℕ)) ++ delimit (bitEncode ([[0]] : List (List ℕ))) ++
    [false], bitEncode ([0] : List ℕ)) = true := by decide

-- A large enough bound does not excuse a forbidden distance or an asymmetric matrix.
example : verify (bitEncode ((2, [[0, 3], [3, 0]], 3) : BottleneckTravelingSalesmanInstance),
    bitEncode ([1, 0] : List ℕ)) = false := by decide

example : verify (bitEncode ((2, [[0, 1], [2, 0]], 2) : BottleneckTravelingSalesmanInstance),
    bitEncode ([1, 0] : List ℕ)) = false := by decide

example : verify ([true], bitEncode ([0] : List ℕ)) = false := by decide

end CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP
