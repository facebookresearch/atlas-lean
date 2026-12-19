/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEGREE-CONSTRAINED SPANNING TREE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), DEGREE-CONSTRAINED
SPANNING TREE (the `K = 2` slice is Hamiltonian path).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

/-!
# DEGREE-CONSTRAINED SPANNING TREE is NP-complete

An undirected graph and a bound `K`. The question is whether the graph has a spanning tree
whose maximum degree is at most `K`. A connected edge set with `n - 1` edges is a tree, so
acyclicity need not be stated separately; the degree bound is stated by forbidding `K + 1`
incident edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DEGREE-CONSTRAINED SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted degreeConstrainedSpanningTree_mem_NP :
    degreeConstrainedSpanningTreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DEGREE-CONSTRAINED SPANNING TREE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DEGREE-CONSTRAINED SPANNING TREE (the `K = 2` slice is Hamiltonian path).
-/
public theorem_wanted satDec_polyManyOneRed_degreeConstrainedSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec degreeConstrainedSpanningTreeDec

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree
