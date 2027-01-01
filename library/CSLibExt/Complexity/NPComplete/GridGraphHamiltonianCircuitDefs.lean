/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Complexity.NPComplete.PlanarInterconnectionGridDefs

/-!
# Induced grid graphs: definitions
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

/-- An instance: the points of `V`, each a pair of integer coordinates, each coordinate an
integer `a - b` given as the pair `(a, b)`. The raw type is any list of such pairs: a site may be
listed more than once, also through different pairs for the same integer (`(1, 0)` and `(2, 1)`
both give `1`); `WellFormed` asks the listed sites to be pairwise distinct, so that the list
enumerates the set `V`. -/
abbrev GridGraphHamiltonianCircuitInstance := List PlanarInterconnectionGrid.EncodedPoint

/-- The site of `ℤ²` encoded by a pair of coordinate pairs. -/
def site (p : (ℕ × ℕ) × (ℕ × ℕ)) : StatMech.Lattice.Site 2 :=
  ![(p.1.1 : ℤ) - p.1.2, (p.2.1 : ℤ) - p.2.2]

/-- Adjacency in `hypercubicLattice 2` is decidable: it is an equation between naturals. -/
instance (x y : StatMech.Lattice.Site 2) :
    Decidable ((StatMech.Lattice.hypercubicLattice 2).Adj x y) :=
  inferInstanceAs (Decidable ((∑ j, (x j - y j).natAbs) = 1))

/-- Well-formedness of an instance: the listed points are pairwise distinct (`V` is a set). -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  (i.map site).Nodup

/-- The edges of the grid graph: the pairs `(u, v)` of list positions with `u < v` below the length
of the list (`|V|` under `WellFormed`) whose sites are adjacent in the infinite grid
`hypercubicLattice 2`. -/
def gridEdges (i : GridGraphHamiltonianCircuitInstance) : List (ℕ × ℕ) :=
  (List.range i.length).flatMap fun u =>
    ((List.range i.length).filter fun v =>
      decide (u < v ∧ (StatMech.Lattice.hypercubicLattice 2).Adj (site (i.getD u ((0, 0), (0, 0))))
        (site (i.getD v ((0, 0), (0, 0)))))).map fun v => (u, v)

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance)

/-- The grid graph as a HAMILTONIAN CIRCUIT instance: one vertex per entry of the list and the
grid edges. The vertex count is the length of the list, so a repeated site counts once per
occurrence (its copies are distinct vertices, not adjacent to each other); under `WellFormed`
the count is `|V|`. -/
def toHamiltonianInstance (i : GridGraphHamiltonianCircuitInstance) :
    HamiltonianCycleUndirectedInstance :=
  (i.length, gridEdges i)

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
