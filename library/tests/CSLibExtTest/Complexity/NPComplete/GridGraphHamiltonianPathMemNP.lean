/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GridGraphHamiltonianPathMemNP

/-!
# Tests for Hamiltonian paths in grid graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.GridGraphHamiltonianPathMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

example : gridGraphHamiltonianPathDec ∈ Cslib.Complexity.NP := gridGraphHamiltonianPath_mem_NP

private abbrev origin := ((0, 0), (0, 0))
private abbrev west := ((0, 1), (0, 0))
private abbrev north := ((0, 0), (1, 0))

private def check (i w : GridGraphHamiltonianCircuitInstance) := verify (bitEncode i, bitEncode w)

-- The corner must be the middle vertex, regardless of the input order.
example : gridEdges [west, north, origin] = [(0, 2), (1, 2)] := by decide +kernel
example : check [west, north, origin] [west, origin, north] = true := by decide +kernel
example : check [west, north, origin] [west, north, origin] = false := by decide +kernel

-- Nonempty, spanning and confined to the input sites.
example : check [] [] = false := by decide +kernel
example : check [origin] [origin] = true := by decide +kernel
example : check [origin, west] [origin] = false := by decide +kernel
example : check [origin, west] [origin, north] = false := by decide +kernel

-- Both steps are legal, but two representations of the origin are still a repetition.
example : check [origin, north, ((1, 1), (0, 0))] [origin, north, ((1, 1), (0, 0))] = false := by
  decide +kernel

-- An empty payload is not an encoded point. An unfinished witness frame is invalid too.
example : verify ([false], [false]) = false := by decide +kernel
example : verify (bitEncode [origin], [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.GridGraphHamiltonianPathMemNP
