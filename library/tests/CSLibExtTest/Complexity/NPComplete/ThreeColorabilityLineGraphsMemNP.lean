/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open MetaMathlibExt.BitstringEncoding

example : threeColorabilityLineGraphsDec ∈ Cslib.Complexity.NP :=
  threeColorabilityLineGraphs_mem_NP

-- Both lists are empty even when the binary vertex count is large.
example : verify (bitEncode ((2 ^ 30, []) : ThreeColorabilityLineGraphsInstance),
    delimit []) = true := by decide

-- A single edge and an isolate. The same root certificate cannot rescue a bad coloring.
private def oneEdge (color : ℕ) : Bool :=
  verify (bitEncode ((3, [(1, 0)]) : ThreeColorabilityLineGraphsInstance),
    delimit (bitEncode ([(0, color)] : List (ℕ × ℕ))) ++
      bitEncode ([(0, 0, 1), (1, 1, 2)] : List Row))

example : oneEdge 1 = true := by decide
example : oneEdge 0 = false := by decide

-- A path with the second edge listed backwards. Repeated records are harmless.
example : checkLine [(0, 1), (2, 1)]
    [(0, 0, 1), (1, 1, 2), (2, 2, 3), (1, 1, 2)] = true := by decide

-- A missing vertex, two copies of one unordered edge, and a spurious adjacency.
example : checkLine [(0, 1)] [(0, 0, 1)] = false := by decide
example : checkLine [(0, 1)] [(0, 0, 1), (1, 1, 0)] = false := by decide
example : checkLine [(0, 1), (1, 2)] [(0, 0, 1), (1, 1, 2), (2, 2, 0)] = false := by decide

-- A malformed row must not pass as a certificate for the empty graph.
example : verify (bitEncode ((0, []) : ThreeColorabilityLineGraphsInstance),
    delimit [] ++ delimit []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
