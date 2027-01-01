/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueDuallyChordalMemNP
meta import CSLibExt.Complexity.NPComplete.CliqueHamiltonianMemNP
meta import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the CLIQUE verifier on dually chordal graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueDuallyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueClawFree (CliqueClawFreeInstance)
open MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

example : cliqueDuallyChordalDec ∈ Cslib.Complexity.NP := cliqueDuallyChordal_mem_NP

private def accepts (i : CliqueClawFreeInstance) (rs : List (ℕ × ℕ)) (s : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode (rs, s))

-- Only three vertices have edges. The two leaves can tie, with the centre ranked later.
private def path : CliqueClawFreeInstance := (2 ^ 40, [(0, 1), (1, 2)], 2)
private def rows : List (ℕ × ℕ) := [(0, 0), (2, 0), (1, 1)]

#guard accepts path rows [2, 1]
#guard !accepts path rows [2, 0]
#guard !accepts path rows [1, 1]
#guard !accepts path [(0, 0), (1, 1)] [0, 1]
#guard !accepts path ((0, 3) :: rows) [0, 1]
#guard !accepts path [(0, 0), (1, 0), (2, 0)] [0, 1]

-- In the four-cycle no closed neighbourhood contains all vertices at distance at most two.
#guard !accepts (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
  [(0, 0), (1, 1), (2, 2), (3, 3)] [0, 1]

-- Isolated vertices need no ranks; a singleton clique still needs a valid label.
#guard accepts (2 ^ 40, [], 1) [] [2 ^ 39]
#guard !accepts (1, [], 1) [] [1]
#guard !accepts (1, [], 0) [] []
#guard !accepts (3, [(0, 1), (1, 0)], 2) rows [0, 1]
#guard !accepts (3, [(0, 0)], 1) rows [0]
#guard !verify ([true], [])
#guard !verify (bitEncode path, [true])

end CSLibExtTest.Complexity.NPComplete.CliqueDuallyChordalMemNP
