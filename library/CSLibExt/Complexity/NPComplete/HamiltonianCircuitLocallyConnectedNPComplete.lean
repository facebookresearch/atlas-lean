/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedSatDecPolyManyOneRedHamiltonianCircuitLocallyConnected
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs is NP-complete

`hamiltonianCircuitLocallyConnected_npComplete` combines membership in NP with the reduction from
SAT.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

/-- **HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS is NP-complete.** The decision problem
HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS belongs to NP, and every decision problem $L$ in
NP has a polynomial-time many-one reduction to it.

Derived here from `hamiltonianCircuitLocallyConnected_mem_NP` and
`satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected` with the Cook–Levin theorem.

Source: [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [GT37] HAMILTONIAN CIRCUIT)][garey1979computers] (not read; unverified);
V. S. Gordon, Y. L. Orlovich, C. N. Potts and V. A. Strusevich, *Hamiltonian properties of
locally connected graphs with bounded vertex degree*, Discrete Applied Mathematics 159 (2011),
1759-1774, doi:10.1016/j.dam.2010.10.005 (NP-complete already for maximum degree 7) (not read;
unverified). -/
theorem hamiltonianCircuitLocallyConnected_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      hamiltonianCircuitLocallyConnectedDec :=
  -- Membership in NP, and NP-hardness carried from SAT (Cook–Levin) along the reduction.
  ⟨hamiltonianCircuitLocallyConnected_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
