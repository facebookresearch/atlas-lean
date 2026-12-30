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
("Remains NP-complete [...] (2) if G is bipartite [Krishnamoorthy, 1975]");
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
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-!
# Remaining SAT reduction for HAMILTONIAN CIRCUIT on comparability graphs

`hamiltonianCircuitComparability_mem_NP` proves NP membership for the bitstring language of
well-formed comparability graphs with a Hamiltonian circuit on at least three vertices. The sole
remaining wanted statement is a polynomial-time many-one reduction from `Cslib.CookLevin.satDec`
to `hamiltonianCircuitComparabilityDec`.
-/

/-- **SAT reduces to HAMILTONIAN CIRCUIT on comparability graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37], comment; Krishnamoorthy
(1975); Johnson (1985), Table 1. -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianCircuitComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitComparabilityDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
