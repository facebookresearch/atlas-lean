/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP

/-!
# HAMILTONIAN CIRCUIT for claw-free graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

/-- **HAMILTONIAN CIRCUIT for claw-free graphs is NP-complete:** the decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT. A. A. Bertossi, "The
edge Hamiltonian path problem is NP-complete", Information Processing Letters 13 (1981), 157-159,
doi:10.1016/0020-0190(81)90048-X. C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva,
"Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022),
184-200, doi:10.1016/j.dam.2021.05.021, Table 1. -/
public theorem hamiltonianCircuitClawFree_npComplete :
    Cslib.Complexity.NPComplete hamiltonianCircuitClawFreeDec :=
  Cslib.Complexity.NPComplete.mk hamiltonianCircuitClawFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hamiltonianCircuitClawFree)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
