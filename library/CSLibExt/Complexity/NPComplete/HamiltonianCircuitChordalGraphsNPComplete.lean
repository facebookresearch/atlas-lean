/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsSatDecPolyManyOneRedHamiltonianCircuitChordalGraphs

/-!
# HAMILTONIAN CIRCUIT on chordal graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

/-- **HAMILTONIAN CIRCUIT on chordal graphs is NP-complete:** the decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT. H. Müller,
"Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298,
doi:10.1016/0012-365X(95)00057-4. A. A. Bertossi and M. A. Bonuccelli, "Hamiltonian circuits in
interval graph generalizations", Information Processing Letters 23 (1986), 195-200,
doi:10.1016/0020-0190(86)90135-3. C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva,
"Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022),
184-200, doi:10.1016/j.dam.2021.05.021, Table 1. -/
public theorem hamiltonianCircuitChordalGraphs_npComplete :
    Cslib.Complexity.NPComplete hamiltonianCircuitChordalGraphsDec :=
  Cslib.Complexity.NPComplete.mk hamiltonianCircuitChordalGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hamiltonianCircuitChordalGraphs)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
