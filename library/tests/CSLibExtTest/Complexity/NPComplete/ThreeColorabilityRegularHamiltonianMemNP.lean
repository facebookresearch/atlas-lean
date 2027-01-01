/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP

/-!
# 3-COLORABILITY on k-regular Hamiltonian graphs: NP membership tests

The tests run the check on decoded instances and certificates that the verifier of
`threeColorabilityRegularHamiltonian_mem_NP` applies. On the square `0 - 1 - 2 - 3 - 0`, with its
edges listed in mixed orientations, a certificate made of the cyclic order `0, 1, 2, 3` and a
proper coloring passes for degree `2`. It fails for degree `3`, for an order whose consecutive
vertices `0, 2` are not adjacent, for an order that repeats a vertex, and for a coloring with equal
colors on an edge. The check `cycleCheck` of the listing, on raw bit strings, rejects the right
order with a vertex written by a non-canonical binary code. The octahedron, which is 4-regular,
passes for degree `4` with its coloring by antipodal pairs and the cycle `0, 2, 1, 4, 3, 5`. A
single vertex passes only for degree `0`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

-- The square `0 - 1 - 2 - 3 - 0` with three colors, its edges written `(1, 0)`, `(1, 2)`,
-- `(3, 2)`, `(3, 0)`.
private abbrev squareMixed : GraphColoringInstance := (4, [(1, 0), (1, 2), (3, 2), (3, 0)], 3)

-- The coloring of the odd vertices by `1` and of the even vertices by `0`.
private abbrev squareColors : List ℕ := [0, 1, 0, 1]

-- The check passes for degree `2` with the cyclic order `0, 1, 2, 3`.
example : check 2 (squareMixed, [0, 1, 2, 3], squareColors) = true := by decide

-- Every vertex of the square has degree `2`, not `3`.
example : check 3 (squareMixed, [0, 1, 2, 3], squareColors) = false := by decide

-- The vertices `0` and `2` of the order `0, 2, 1, 3` are not adjacent.
example : check 2 (squareMixed, [0, 2, 1, 3], squareColors) = false := by decide

-- The order `0, 1, 0, 1` has adjacent consecutive vertices but repeats them.
example : check 2 (squareMixed, [0, 1, 0, 1], squareColors) = false := by decide

-- The adjacent vertices `2` and `3` have the same color.
example : check 2 (squareMixed, [0, 1, 2, 3], [0, 1, 2, 2]) = false := by decide

-- The order `0, 1, 2, 3` with the vertex `2` written as the non-canonical code `[false]`, which
-- also decodes to `2`, is rejected.
example : cycleCheck (bitEncode squareMixed.1) (bitEncode squareMixed.2.1)
    (delimit [] ++ delimit [true] ++ delimit [false] ++ delimit [true, true]) = false := by
  decide

-- The edges `(i, j)`, `i < j`, of the octahedron on the vertices `0, …, 5`: two vertices are
-- adjacent unless they form one of the antipodal pairs `{0, 1}`, `{2, 3}`, `{4, 5}`, that is,
-- unless `i / 2 = j / 2`.
private def octahedronEdges : List (ℕ × ℕ) :=
  ((List.range 6).product (List.range 6)).filter fun e => e.1 < e.2 && e.1 / 2 != e.2 / 2

-- The octahedron with three colors passes for degree `4`, with the cycle `0, 2, 1, 4, 3, 5` and the
-- coloring `v ↦ v / 2` of the antipodal pairs.
example : check 4 ((6, octahedronEdges, 3), [0, 2, 1, 4, 3, 5], (List.range 6).map (· / 2)) =
    true := by
  decide +kernel

-- A single vertex has degree `0`: it passes for `k = 0` and fails for `k = 1`.
example : check 0 ((1, [], 3), [], []) = true := by decide

example : check 1 ((1, [], 3), [], []) = false := by decide

-- The membership theorem applies to `k = 5`.
example : threeColorabilityRegularHamiltonianDec 5 ∈ Cslib.Complexity.NP :=
  threeColorabilityRegularHamiltonian_mem_NP 5 (by decide)

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP
