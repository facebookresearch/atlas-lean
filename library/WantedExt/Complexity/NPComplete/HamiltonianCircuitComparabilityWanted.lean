/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CIRCUIT on comparability graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, comment
noting NP-completeness for bipartite graphs (citing Krishnamoorthy 1975) (not read; unverified);
M. S. Krishnamoorthy, "An NP-hard problem in bipartite graphs", ACM SIGACT News 7(1) (1975), 26,
doi:10.1145/990518.990521;
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3)
(1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (comparability graphs, HAMILTONIAN
CIRCUIT: NP-complete, citing T. Akiyama, T. Nishizeki and N. Saito, "NP-completeness of the
Hamiltonian cycle problem for bipartite graphs", Journal of Information Processing 3 (1980),
73-76);
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298, doi:10.1016/0012-365X(95)00057-4.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

/-!
# HAMILTONIAN CIRCUIT on comparability graphs is NP-complete

INSTANCE: a comparability graph `G = (V, E)`.
QUESTION: does `G` contain a Hamiltonian circuit?

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs` ([GT37]: a simple graph on
`Fin n` given by an edge list; a Hamiltonian circuit needs at least three vertices). The
restriction adds that the graph is a comparability graph.

A comparability graph (a transitively orientable graph) is the comparability graph of a partial
order: `ComparabilityGraphSandwich.IsComparabilityGraph` from
`CSLibExt.Complexity.NPComplete.ComparabilityGraphSandwichDefs` (some strict partial order `r`
on the vertices, Mathlib's `IsStrictOrder`, makes two vertices adjacent exactly when they are
comparable under `r`), as in `FeedbackVertexSetComparabilityWanted`.

Garey and Johnson record that HAMILTONIAN CIRCUIT remains NP-complete for bipartite graphs
(Krishnamoorthy 1975), Johnson's Table 1 (1985) lists it as NP-complete for comparability
graphs (citing Akiyama, Nishizeki and Saito 1980, bipartite graphs), and Müller (1996) proves it
NP-complete for chordal bipartite graphs. Every bipartite graph is a comparability graph:
ordering each vertex of one side below its neighbors on the other side is a strict partial order
(there are no chains of length 2, so transitivity holds vacuously) whose comparable pairs are
exactly the edges. Membership in NP: the certificate is a Hamiltonian circuit together with a
transitive orientation of `G`, both checkable in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the remaining membership half of NP-completeness described in
`WantedExt/README.md`: membership of `hamiltonianCircuitComparabilityDec` in
`Cslib.Complexity.NP`. The reduction `satDec_polyManyOneRed_hamiltonianCircuitComparability` is
proved in `CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityHardness`.
-/

/-- **HAMILTONIAN CIRCUIT on comparability graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianCircuitComparability_mem_NP :
    hamiltonianCircuitComparabilityDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
