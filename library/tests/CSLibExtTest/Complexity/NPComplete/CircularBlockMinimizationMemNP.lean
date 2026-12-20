/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularBlockMinimizationMemNP
meta import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the circular block minimization verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularBlockMinimizationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
open MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

example : circularBlockMinimizationDec ∈ Cslib.Complexity.NP := circularBlockMinimization_mem_NP

private def witness (t : List ℕ) (B : List (List Bool)) :=
  delimit (bitEncode t) ++ (B.map delimit).flatten

private def check (i : ConsecutiveBlockMinimizationInstance) (t : List ℕ) (B : List (List Bool)) :=
  verify (bitEncode i, witness t B)

-- The end bits are in the same block. A constant row contributes nothing.
#guard check (3, [[true, false, true], [true, true, true]], 1) [0, 1, 2]
  [[true, false, true], [true, true, true]]

-- Both transitions cross the boundary. The budget is global and may be noncanonically encoded.
private def rows := [[false, true], [false, true]]
#guard !check (2, rows, 1) [0, 1] rows
#guard verify (delimit [false] ++ delimit (bitEncode rows) ++ [false], witness [0, 1] rows)

private def alternating : ConsecutiveBlockMinimizationInstance :=
  (4, [[true, false, true, false]], 1)

#guard !check alternating [0, 1, 2, 3] [[true, false, true, false]]
#guard check alternating [0, 2, 1, 3] [[true, true, false, false]]

-- A false display and a repeated index cannot certify the smaller count.
#guard !check alternating [0, 1, 2, 3] [[true, true, false, false]]
#guard !check alternating [0, 0, 1, 3] [[true, true, false, false]]

-- A matrix with no rows needs no permutation, even for a large binary column count.
#guard verify (bitEncode ((2 ^ 40, [], 1) : ConsecutiveBlockMinimizationInstance), [])
#guard check (0, [[], []], 1) [] [[], []]

-- Invalid dimensions, zero budget, undecodable instance, and truncated certificate.
#guard !check (1, [[true, false]], 1) [0] [[true]]
#guard !check (1, [[true]], 0) [0] [[true]]
#guard !verify ([true], [])
#guard !verify (bitEncode alternating, delimit (bitEncode ([0, 2, 1, 3] : List ℕ)) ++ [true])

end CSLibExtTest.Complexity.NPComplete.CircularBlockMinimizationMemNP
