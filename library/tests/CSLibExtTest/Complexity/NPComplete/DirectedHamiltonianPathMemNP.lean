/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathMemNP

/-!
# Directed Hamiltonian path verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedHamiltonianPathMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
  (HamiltonianCycleDirectedInstance)

example : directedHamiltonianPathDec ∈ Cslib.Complexity.NP := directedHamiltonianPath_mem_NP

-- The last vertex need not have a successor. No vertices at all, however, is malformed.
example : verifyOrder (bitEncode ((1, []) : HamiltonianCycleDirectedInstance),
    bitEncode ([0] : List ℕ)) = true := by decide +kernel

example : verifyOrder (bitEncode ((0, []) : HamiltonianCycleDirectedInstance), []) = false := by
  decide +kernel

private def graph : HamiltonianCycleDirectedInstance := (3, [(2, 0), (0, 1), (0, 2)])

-- The short spelling of 2 is valid in the order 2 → 0 → 1. Reversing the order fails.
example : verifyOrder (bitEncode graph, delimit [false] ++ bitEncode ([0, 1] : List ℕ)) = true := by
  decide +kernel

example : verifyOrder (bitEncode graph, bitEncode ([1, 0, 2] : List ℕ)) = false := by
  decide +kernel

-- 2 → 0 → 2 follows arcs and uses three different frames, but repeats a vertex.
example : verifyOrder (bitEncode graph, delimit [false] ++ bitEncode ([0, 2] : List ℕ)) =
    false := by decide +kernel

-- Appending a second spelling of 0 → 2 makes the graph malformed, even with a valid order.
example : verifyOrder (bitEncode graph ++ delimit (delimit [] ++ [false]),
    bitEncode ([2, 0, 1] : List ℕ)) = false := by decide +kernel

-- Truncated instance and certificate frames are both rejected.
example : verifyOrder ([true], bitEncode ([0] : List ℕ)) = false := by decide +kernel

example : verifyOrder (bitEncode graph, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.DirectedHamiltonianPathMemNP
