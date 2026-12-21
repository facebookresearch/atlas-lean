/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CIRCUIT on circle graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT;
P. Damaschke, "The Hamiltonian circuit problem for circle graphs is NP-complete",
Information Processing Letters 32 (1989), 1-2, doi:10.1016/0020-0190(89)90059-8.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit

/-!
# The reduction from SAT to HAMILTONIAN CIRCUIT on circle graphs

This module states the reduction half of NP-completeness. Membership in NP is
`circleGraphHamiltonianCircuit_mem_NP` in
`CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP`.
-/

/-- **SAT reduces to HAMILTONIAN CIRCUIT on circle graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Damaschke (1989). -/
public theorem_wanted satDec_polyManyOneRed_circleGraphHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circleGraphHamiltonianCircuitDec

end MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
