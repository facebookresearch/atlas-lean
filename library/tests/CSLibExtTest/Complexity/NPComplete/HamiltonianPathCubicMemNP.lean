/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathCubicMemNP

/-!
# Tests for the cubic Hamiltonian path verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

example : hamiltonianPathCubicDec ∈ Cslib.Complexity.NP := hamiltonianPathCubic_mem_NP

private def completeFour : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

-- Every step traverses a listed edge in the opposite direction.
example : verify (bitEncode completeFour, bitEncode ([3, 2, 1, 0] : List ℕ)) = true := by
  decide +kernel

-- A noncanonical spelling of vertex 2 still gives a valid ordering.
example : verify (bitEncode completeFour, delimit [false] ++ bitEncode ([1, 0, 3] : List ℕ)) =
    true := by decide +kernel

-- Every step is legal, but a repeated vertex leaves one vertex uncovered.
example : verify (bitEncode completeFour, bitEncode ([0, 1, 2, 0] : List ℕ)) = false := by
  decide +kernel

-- Adding a reversed edge preserves the simple graph but makes the input malformed.
example : verify (bitEncode (4, (1, 0) :: completeFour.2), bitEncode ([0, 1, 2, 3] : List ℕ)) =
    false := by decide +kernel

-- The triangle has a Hamiltonian path but is not cubic.
example : verify (bitEncode ((3, [(0, 1), (1, 2), (0, 2)]) : HamiltonianPathUndirectedInstance),
    bitEncode ([0, 1, 2] : List ℕ)) = false := by decide +kernel

private def prism : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)])

-- A path need not close up: 4 and 0 are not adjacent.
example : verify (bitEncode prism, bitEncode ([0, 1, 2, 5, 3, 4] : List ℕ)) = true := by
  decide +kernel

-- The same cubic graph, but now the step from 2 to 3 is missing.
example : verify (bitEncode prism, bitEncode ([0, 1, 2, 3, 4, 5] : List ℕ)) = false := by
  decide +kernel

example : verify (bitEncode completeFour, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicMemNP
