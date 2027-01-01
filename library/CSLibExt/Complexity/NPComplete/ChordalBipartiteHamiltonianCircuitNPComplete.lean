/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitHardness
import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitChordalBipartiteHamiltonianCircuitMemNP

/-!
# HAMILTONIAN CIRCUIT on chordal bipartite graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

/-- **HAMILTONIAN CIRCUIT on chordal bipartite graphs is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT. H. Müller,
"Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298,
doi:10.1016/0012-365X(95)00057-4. -/
public theorem chordalBipartiteHamiltonianCircuit_npComplete :
    Cslib.Complexity.NPComplete chordalBipartiteHamiltonianCircuitDec :=
  Cslib.Complexity.NPComplete.mk chordalBipartiteHamiltonianCircuit_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit)

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
