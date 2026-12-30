/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuitMemNP

/-!
# Tests for the NP verifier of HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS

A site is written `((a, b), (c, d))` for the point with coordinates `(a - b, c - d)`. The triangle
`(0, 0)`, `(1, 0)`, `(0, 1)` has the Hamiltonian circuit `0, 1, 2`; the certificate `good` lists it
with the keys `0, 1, 2`. The other certificates change one ingredient at a time, and the examples
show which test rejects each of them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)
open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance)
open MaximumLeafSpanningTree (ascending)

private abbrev triangle : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0))]

private abbrev good : ℕ × List (ℕ × ℕ) := (3, [(0, 0), (1, 1), (2, 2)])

private theorem accepted : verifier (bitEncode triangle, bitEncode good) = true := by
  decide +kernel

-- The accepted certificate shows that the triangle is well formed and has a Hamiltonian circuit.
example : GridGraphHamiltonianCircuit.WellFormed triangle ∧
    HamiltonianCycleUndirectedFeasible (toHamiltonianInstance triangle) :=
  sound ((verifier_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)).1 accepted)

-- Coordinates are differences: `(1, 1)` names the same integer as `(0, 0)`, and the point
-- `((2, 1), (0, 0))`, that is `(1, 0)`, neighbours the origin. The point `(1, 1)` does not, the
-- point `(1, -1)` does.
example : sameSite ((1, 1), (0, 0)) ((0, 0), (0, 0)) = true ∧
    neighbour ((2, 1), (0, 0)) ((0, 0), (0, 0)) = true ∧
    neighbour ((1, 0), (1, 0)) ((0, 0), (0, 0)) = false ∧
    neighbour ((1, 0), (0, 1)) ((0, 0), (0, 0)) = true := by
  decide +kernel

-- Keys out of order are rejected by the ascending test alone.
private abbrev unordered : ℕ × List (ℕ × ℕ) := (3, [(1, 0), (0, 1), (2, 2)])

example : ascending Prod.fst unordered.2 (3, 0) = false ∧ keyed triangle unordered.2 = true ∧
    closes triangle unordered.2 = true := by
  decide +kernel

example : verifier (bitEncode triangle, bitEncode unordered) = false := by
  decide +kernel

-- The rhombus `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` of two triangles has the Hamiltonian circuit
-- `0, 1, 3, 2`.
private abbrev rhombus : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))]

example : verifier (bitEncode rhombus,
    bitEncode ((4, [(0, 0), (1, 1), (2, 3), (3, 2)]) : ℕ × List (ℕ × ℕ))) = true := by
  decide +kernel

-- The closed walk `0, 1, 0, 1` makes only neighbour steps and has increasing keys, but visits the
-- site `0` under two keys; only `keyed` rejects it.
private abbrev backForth : ℕ × List (ℕ × ℕ) := (4, [(0, 0), (1, 1), (2, 0), (3, 1)])

example : ascending Prod.fst backForth.2 (4, 0) = true ∧ keyed rhombus backForth.2 = false ∧
    closes rhombus backForth.2 = true := by
  decide +kernel

example : verifier (bitEncode rhombus, bitEncode backForth) = false := by
  decide +kernel

-- On three sites in a row the steps `0, 1` and `1, 2` are neighbours, but the closing step from
-- `(2, 0)` back to `(0, 0)` is not; only `closes` rejects the circuit.
private abbrev row : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0))]

example : ascending Prod.fst good.2 (3, 0) = true ∧ keyed row good.2 = true ∧
    closes row good.2 = false := by
  decide +kernel

example : verifier (bitEncode row, bitEncode good) = false := by
  decide +kernel

-- Listing the origin twice, as `((0, 0), (0, 0))` and as `((1, 1), (1, 1))`, makes the instance
-- malformed. The circuit `0, 1, 3, 2` makes only neighbour steps, but visits the origin under two
-- keys; only `keyed` rejects it.
private abbrev twice : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 1), (1, 1))]

example : ascending Prod.fst [(0, 0), (1, 1), (2, 3), (3, 2)] (4, 0) = true ∧
    keyed twice [(0, 0), (1, 1), (2, 3), (3, 2)] = false ∧
    closes twice [(0, 0), (1, 1), (2, 3), (3, 2)] = true := by
  decide +kernel

example : verifier (bitEncode twice,
    bitEncode ((4, [(0, 0), (1, 1), (2, 3), (3, 2)]) : ℕ × List (ℕ × ℕ))) = false := by
  decide +kernel

-- The triangle `(1, 0)`, `(0, 1)`, `(1, 1)` has the circuit `0, 1, 2`. A position beyond the list
-- reads as the origin, which neighbours the sites before and after it and is not listed; only the
-- range test rejects the certificate.
private abbrev upper : GridGraphHamiltonianCircuitInstance :=
  [((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))]

example : verifier (bitEncode upper, bitEncode good) = true := by
  decide +kernel

example : ascending Prod.fst [(0, 0), (1, 1), (2, 3)] (3, 0) = true ∧
    ([(0, 0), (1, 1), (2, 3)].all fun ρ => decide (ρ.2 < 3)) = false ∧
    keyed upper [(0, 0), (1, 1), (2, 3)] = true ∧ closes upper [(0, 0), (1, 1), (2, 3)] = true := by
  decide +kernel

example : verifier (bitEncode upper,
    bitEncode ((3, [(0, 0), (1, 1), (2, 3)]) : ℕ × List (ℕ × ℕ))) = false := by
  decide +kernel

-- Two sites are too few for a circuit, although the walk `0, 1` passes the other tests.
private abbrev two : GridGraphHamiltonianCircuitInstance := [((0, 0), (0, 0)), ((1, 0), (0, 0))]

example : ascending Prod.fst [(0, 0), (1, 1)] (2, 0) = true ∧ keyed two [(0, 0), (1, 1)] = true ∧
    closes two [(0, 0), (1, 1)] = true := by
  decide +kernel

example : verifier (bitEncode two, bitEncode ((2, [(0, 0), (1, 1)]) : ℕ × List (ℕ × ℕ))) =
    false := by
  decide +kernel

-- A circuit with fewer entries than sites passes the other tests: the walk `0, 1` on the triangle
-- makes only neighbour steps, with increasing keys and positions in range.
example : ascending Prod.fst [(0, 0), (1, 1)] (3, 0) = true ∧
    ([(0, 0), (1, 1)].all fun ρ => decide (ρ.2 < 3)) = true ∧
    keyed triangle [(0, 0), (1, 1)] = true ∧ closes triangle [(0, 0), (1, 1)] = true := by
  decide +kernel

example : verifier (bitEncode triangle, bitEncode ((3, [(0, 0), (1, 1)]) : ℕ × List (ℕ × ℕ))) =
    false := by
  decide +kernel

-- A bound that differs from the number of sites is rejected.
example : verifier (bitEncode rhombus, bitEncode good) = false := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : verifier (bitEncode triangle, [true]) = false := by
  decide +kernel

example : triangularGridGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP :=
  triangularGridGraphHamiltonianCircuit_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit
