/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP

/-!
# HAMILTONIAN CIRCUIT on `k`-regular graphs is NP-complete for every fixed `k ≥ 4`
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular

/-- **HAMILTONIAN CIRCUIT on `k`-regular graphs is NP-complete for each fixed `k ≥ 4`:** the
corresponding decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: C. Picouleau, "Complexity of the Hamiltonian cycle in regular graph problem", Theoretical
Computer Science 131(2) (1994), 463-473, doi:10.1016/0304-3975(94)90185-6 (abstract). M. R. Garey
and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W.
H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT. ISGCI, *Information System on Graph
Classes and their Inclusions*, classes "4-regular" (gc_1101) and "5-regular" (gc_1104), problem
Hamiltonian cycle. -/
public theorem hamiltonianCircuitRegular_npComplete (k : ℕ) (hk : 4 ≤ k) :
    Cslib.Complexity.NPComplete (hamiltonianCircuitRegularDec k) :=
  Cslib.Complexity.NPComplete.mk (hamiltonianCircuitRegular_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_hamiltonianCircuitRegular k hk))

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular
