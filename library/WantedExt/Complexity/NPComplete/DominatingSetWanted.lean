/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMINATING SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), DOMINATING SET.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.DominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-!
# DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some set of at most `K` vertices
dominates the graph: every vertex is in the set or adjacent to a vertex in the set.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the hardness half of NP-completeness described in `WantedExt/README.md`: a
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from VERTEX COVER
(`Cslib.Complexity.Karp.vertexCoverDec`). Membership in `Cslib.Complexity.NP` is proved as
`dominatingSet_mem_NP` in `CSLibExt.Complexity.NPComplete.DominatingSet.Membership`.
-/


/-- **VERTEX COVER reduces to DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DOMINATING SET. -/
public theorem_wanted vertexCoverDec_polyManyOneRed_dominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec dominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
