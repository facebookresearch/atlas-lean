/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuadraticAssignmentMemNP
meta import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
meta import CSLibExt.Computability.Complexity.Karp.PartitionReductions
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the quadratic assignment verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.QuadraticAssignment

private def instanceWithBound (K : ℕ) : QuadraticAssignmentInstance :=
  (2, [[1, 2], [3, 4]], [[5, 6], [7, 8]], K)

-- Swapping the locations costs exactly 60; the identity costs 70.
#guard verify (bitEncode (instanceWithBound 60), bitEncode ([1, 0] : List ℕ))
#guard !verify (bitEncode (instanceWithBound 60), bitEncode ([0, 1] : List ℕ))
#guard !verify (bitEncode (instanceWithBound 59), bitEncode ([1, 0] : List ℕ))

#guard verify (bitEncode ((0, [], [], 0) : QuadraticAssignmentInstance), [])
#guard !verify (bitEncode ((1, [[0]], [[]], 0) : QuadraticAssignmentInstance),
  bitEncode ([0] : List ℕ))
#guard !verify (bitEncode ((2 ^ 100, [], [], 0) : QuadraticAssignmentInstance), [])
#guard !verify ([true], [])

-- The certificate decoder admits a noncanonical code for 2, but both codes denote one location.
private def zeroInstance : QuadraticAssignmentInstance :=
  let M := List.replicate 3 [0, 0, 0]
  (3, M, M, 0)

#guard verify (bitEncode zeroInstance, delimit [] ++ delimit [true] ++ delimit [false])
#guard !verify (bitEncode zeroInstance, delimit [] ++ delimit [false] ++ delimit [false, true])

end CSLibExtTest.Complexity.NPComplete.QuadraticAssignmentMemNP
