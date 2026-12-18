/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EDGE COLORING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EDGE COLORING; I. Holyer,
"The NP-completeness of edge-coloring" (1981).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.EdgeColoringDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

/-!
# EDGE COLORING is NP-complete

An undirected graph and a bound `K`. The question is whether the chromatic index is at most
`K`: a coloring of the edges with colors `0, …, K - 1` in which edges sharing an endpoint
differ.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EDGE COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted edgeColoring_mem_NP :
    edgeColoringDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EDGE COLORING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EDGE COLORING; I. Holyer, "The NP-completeness of edge-coloring" (1981).
-/
public theorem_wanted satDec_polyManyOneRed_edgeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeColoringDec

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring
