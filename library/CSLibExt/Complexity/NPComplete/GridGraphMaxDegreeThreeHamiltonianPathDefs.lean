/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs

/-!
# HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3: definitions

INSTANCE: a finite nonempty set `V` of points of `ℤ²` whose grid graph `G` (an edge between two
points exactly when they are at Euclidean distance `1`) has maximum degree at most `3`.
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (the
endpoints are not specified)?

The instance type, well-formedness of distinct sites, and the grid edge list `gridEdges` come from
`GridGraphHamiltonianCircuitDefs`. The Hamiltonian-path question and its vertex-count
well-formedness come from `HamiltonianPathUndirectedDefs`. `WellFormed` adds the maximum-degree
bound `SimpleGraph.degree v ≤ 3` at every vertex.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

## References

* [C. H. Papadimitriou and U. V. Vazirani, *On two geometric problems related to the travelling
  salesman problem*][papadimitriou1984two] (not read; unverified).
* [A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter,
  *Hamilton paths in grid graphs*][itai1982hamilton] (not read; unverified).
* [ISGCI, *Information System on Graph Classes and their Inclusions*
  (class `gc_1114`)][isgci_gc1114] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance gridEdges)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible)

open Classical in
/-- Well-formedness of an instance: the listed points are pairwise distinct, the grid graph is a
well-formed HAMILTONIAN PATH instance (at least one point), and every point has at most `3`
neighbours in it. -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    HamiltonianPathUndirected.WellFormed (i.length, gridEdges i) ∧
    ∀ v, (HamiltonianPathUndirected.Graph (i.length, gridEdges i)).degree v ≤ 3

open Classical in
/-- HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 as a decision problem over bitstrings. -/
noncomputable def gridGraphMaxDegreeThreeHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible (i.length, gridEdges i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath
