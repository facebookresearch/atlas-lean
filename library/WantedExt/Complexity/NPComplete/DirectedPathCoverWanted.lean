/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED PATH COVER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PATH COVER (the `K = 1`
slice is Hamiltonian path).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs
public import CSLibExt.Complexity.NPComplete.DirectedPathCoverMemNP


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

/-!
# DIRECTED PATH COVER is NP-complete

A directed graph and a bound `K`. The question is whether all vertices can be covered by at
most `K` directed paths: simple vertex-disjoint paths (singleton paths allowed) whose vertex
sets partition the vertex set.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `directedPathCover_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.DirectedPathCoverMemNP`.
-/

/-- **SAT reduces to DIRECTED PATH COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PATH COVER (the `K = 1` slice is Hamiltonian path). -/
public theorem_wanted satDec_polyManyOneRed_directedPathCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedPathCoverDec

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
