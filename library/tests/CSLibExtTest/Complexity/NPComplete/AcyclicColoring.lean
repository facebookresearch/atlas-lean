/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AcyclicColoring

/-!
# Tests for the ACYCLIC COLORING verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.AcyclicColoring

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.AcyclicColoring

example : acyclicColoringDec ∈ Cslib.Complexity.NP := acyclicColoring_mem_NP

private def square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3)

-- With three colors, each two-color graph with edges is a path of length two.
private def cuts : List (List ℕ) := [[0], [0, 1], [2], [2, 3]]

example : verify (bitEncode square,
    bitEncode (([(0, 1), (1, 0), (0, 2), (2, 0)], cuts) : Cert)) = true := by
  decide +kernel

-- With just two colors, the same cuts still separate the designated endpoints,
-- but now they cross another edge with the same two colors.
example : verify (bitEncode square,
    bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)], cuts) : Cert)) = false := by
  decide +kernel

-- No colors or cuts are needed for isolated vertices.
example : verify (bitEncode ((1000000, [], 1) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = true := by
  decide +kernel

-- Even the empty graph requires a positive color bound.
example : verify (bitEncode ((0, [], 0) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = false := by
  decide +kernel

example : verify ([true], bitEncode (([], []) : Cert)) = false := by decide +kernel

example : verify (bitEncode square, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.AcyclicColoring
