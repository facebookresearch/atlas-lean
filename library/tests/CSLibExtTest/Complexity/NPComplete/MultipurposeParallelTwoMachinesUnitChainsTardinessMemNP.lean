/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessMemNP
meta import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
meta import CSLibExt.Computability.Complexity.Karp.PartitionReductions
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Tests for the two-machine total-tardiness verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

private def two (d : List ℕ) (k : ℕ) : MultipurposeParallelTwoMachinesUnitChainsTardinessInstance :=
  (((2, [[(1, [1])], [(1, [2])]], k), []), d)

private def witness (allowances : List ℕ) : List Bool :=
  bitEncode ((([(1, 0), (2, 0)], []), allowances) : Certificate)

-- The two jobs can run simultaneously. The first job is one unit late.
#guard verify (bitEncode (two [0, 1] 1), witness [1, 0])

-- The allowances must cover the actual tardiness, and their sum must fit the budget.
#guard !verify (bitEncode (two [0, 1] 1), witness [0, 0])
#guard !verify (bitEncode (two [0, 1] 0), witness [1, 0])

-- Missing due dates, missing allowances and undecodable instances are rejected.
#guard !verify (bitEncode (two [1] 0), witness [0, 0])
#guard !verify (bitEncode (two [1, 1] 0), witness [0])
#guard !verify ([true], witness [0, 0])

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessMemNP
