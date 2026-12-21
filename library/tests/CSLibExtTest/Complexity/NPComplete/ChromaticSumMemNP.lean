/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticSumMemNP

/-!
# Tests for the sparse CHROMATIC SUM verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticSumMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChromaticSum
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

example : chromaticSumDec ∈ Cslib.Complexity.NP := chromaticSum_mem_NP

-- One edge and one isolated vertex: the color sum is 1 + 2 + 1, not 1 + 2.
private def oneEdge (k : ℕ) : List Bool := bitEncode ((3, [(0, 1)], k) : GraphColoringInstance)

private def cert (vs ds : List ℕ) : List Bool :=
  delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ bitEncode (vs, ds)

example : verify (oneEdge 4, cert [0, 1] [0, 1]) = true := by decide
example : verify (oneEdge 3, cert [0, 1] [0, 1]) = false := by decide

-- Omitting an endpoint or including a conflicting second row cannot fool the verifier.
example : verify (oneEdge 4, cert [0] [0]) = false := by decide
example : verify (oneEdge 4, cert [0, 1, 1] [0, 1, 0]) = false := by decide

-- All vertices are isolated, so the table can be empty.
example : verify (bitEncode ((32, [], 32) : GraphColoringInstance), [false, false]) = true := by
  decide

-- Even for the empty graph the bound must be positive.
example : chromaticSumDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  classical
  simp [chromaticSumDec, WellFormed]

example : chromaticSumDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.ChromaticSumMemNP
