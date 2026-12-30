/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP

/-!
# Tests for Hamiltonian circuits in comparability graphs

The verifier accepts valid certificates for `C₄` and `K₃`. The listed circuit passes the cycle
check for `C₅`, but all 32 orientations are rejected. The negative cases also cover malformed
certificates and inputs, a missing closing edge, and an empty edge list on `2 ^ 100` vertices.
-/

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian (cycleCheck)

private def square := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def squareCert := ([0, 1, 2, 3], [true, false, true, false])

-- The two sources of the oriented square are 0 and 2. Directing all edges cyclically fails.
#guard verifyCertificate (4, square) squareCert
#guard !verifyCertificate (4, square) ([0, 1, 2, 3], [true, true, true, true])
#guard !verifyCertificate (4, square) ([0, 1, 0, 3], squareCert.2)
#guard !verifyCertificate (4, square) ([0, 1, 2, 3], [true, false, true])

-- The triangle needs a shortcut, while a directed triangle does not have one.
#guard verifyCertificate (3, [(0, 1), (1, 2), (2, 0)]) ([0, 1, 2], [true, true, false])
#guard !verifyCertificate (3, [(0, 1), (1, 2), (2, 0)]) ([0, 1, 2], [true, true, true])

private def pentagon := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

-- The listed order traverses the pentagon, but none of its 32 orientations works.
#guard cycleCheck (bitEncode (5 : ℕ)) (bitEncode pentagon) (bitEncode (List.range 5))
#guard (List.range 32).all fun mask =>
  !verifyCertificate (5, pentagon) (List.range 5, (List.range 5).map mask.testBit)

-- The missing closing edge is not a cycle. A reversed duplicate is not a simple input.
#guard !verifyCertificate (4, square.take 3) ([0, 1, 2, 3], [true, false, true])
#guard !verifyCertificate (4, square ++ [(1, 0)]) (squareCert.1, squareCert.2 ++ [false])
#guard !verifyCertificate (2, [(0, 1)]) ([0, 1], [true])
#guard !verifyCertificate (2 ^ 100, []) ([], [])

example : hamiltonianCircuitComparabilityDec [true] = false := rfl
