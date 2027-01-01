/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN PATH IN LINE GRAPHS is NP-complete

Sources:
A. A. Bertossi, "The edge Hamiltonian path problem is NP-complete", Information Processing
Letters 13 (1981), 157-159, doi:10.1016/0020-0190(81)90048-X (not read; unverified);
recorded in M. Lampis, K. Makino, V. Mitsou and Y. Uno, "Parameterized edge Hamiltonicity",
Discrete Applied Mathematics 248 (2018), 68-78, doi:10.1016/j.dam.2017.04.045, Section 1
(not read; unverified).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

/-!
# HAMILTONIAN PATH IN LINE GRAPHS is NP-complete

The input is a finite simple undirected graph `G`. The question is whether its edges can be
ordered so that consecutive edges share an endpoint, equivalently whether the line graph of
`G` has a Hamiltonian path. This includes the empty ordering for an edgeless graph.

`CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathMemNP` proves membership in NP.
The remaining obligation is a polynomial-time many-one reduction from SAT.
-/

/-- **SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1981). -/
public theorem_wanted satDec_polyManyOneRed_lineGraphHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lineGraphHamiltonianPathDec

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
