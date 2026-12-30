/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathMemNP

namespace CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

private theorem membership : lineGraphHamiltonianPathDec ∈ Cslib.Complexity.NP :=
  lineGraphHamiltonianPath_mem_NP

-- The last edge must come between the first two.
private abbrev root : HamiltonianPathUndirectedInstance := (4, [(0, 1), (2, 3), (2, 1)])

private theorem reordered : verify (bitEncode root,
    bitEncode ([(2, 3), (2, 1), (0, 1)] : List (ℕ × ℕ))) = true := by decide

private theorem wrongOrder : verify (bitEncode root, bitEncode root.2) = false := by decide

-- Length and consecutive intersections alone would not detect the missing edge.
private theorem missingEdge : verify (bitEncode root,
    bitEncode ([(0, 1), (2, 1), (0, 1)] : List (ℕ × ℕ))) = false := by decide

private theorem reversedCopy : verify
    (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance),
      bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) = false := by decide

-- A noncanonical vertex count does not invalidate the empty path; a zero count does.
private theorem emptyOrder : verify (delimit [false], []) = true := by decide
private theorem noVertices : verify (delimit [], []) = false := by decide
private theorem truncated : verify ([true], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPath
