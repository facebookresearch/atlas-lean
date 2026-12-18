/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ComparabilityGraphSandwichDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# HAMILTONIAN CIRCUIT on comparability graphs: definitions

INSTANCE: a comparability graph `G = (V, E)`.
QUESTION: does `G` contain a Hamiltonian circuit?

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs` ([GT37]: a simple graph on
`Fin n` given by an edge list; a Hamiltonian circuit needs at least three vertices). The
restriction adds that the graph is a comparability graph
(`ComparabilityGraphSandwich.IsComparabilityGraph`, from
`CSLibExt.Complexity.NPComplete.ComparabilityGraphSandwichDefs`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
  Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, comment on
  bipartite graphs (not read; unverified).
* M. S. Krishnamoorthy, "An NP-hard problem in bipartite graphs", ACM SIGACT News 7(1) (1975), 26,
  doi:10.1145/990518.990521 (not read; unverified).
* D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3)
  (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (not read; unverified).
* H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
  291-298, doi:10.1016/0012-365X(95)00057-4 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance (a simple edge
list on `Fin n`, `n > 0`) whose graph is a comparability graph. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on comparability graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
