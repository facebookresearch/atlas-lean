/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitHardness
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit

/-- **HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS is NP-complete.** The HAMILTONIAN CIRCUIT IN
UNDIRECTED PATH GRAPHS decision problem lies in NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Instance: an undirected path graph `G = (V, E)`, that is, the vertex intersection graph of a family
of paths in an undirected tree. Question: does `G` have a Hamiltonian circuit, that is, a simple
cycle through every vertex?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT; A. A. Bertossi and M.
A. Bonuccelli, "Hamiltonian circuits in interval graph generalizations", Information Processing
Letters 23 (1986), 195-200, doi:10.1016/0020-0190(86)90135-3; ISGCI (Information System on Graph
Classes and their Inclusions), class undirected path (gc_129), problem Hamiltonian cycle:
NP-complete [Bertossi and Bonuccelli 1986]. -/
public theorem undirectedPathGraphHamiltonianCircuit_npComplete :
    Cslib.Complexity.NPComplete undirectedPathGraphHamiltonianCircuitDec :=
  Cslib.Complexity.NPComplete.mk undirectedPathGraphHamiltonianCircuit_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_undirectedPathGraphHamiltonianCircuit)

end MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit
