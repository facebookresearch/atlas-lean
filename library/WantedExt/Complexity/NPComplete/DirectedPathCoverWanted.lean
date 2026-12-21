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
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs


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

The module states the remaining half of NP-completeness described in `WantedExt/README.md`:
membership in `Cslib.Complexity.NP`. The polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`) is proved in
`CSLibExt.Complexity.NPComplete.DirectedPathCoverHardness`.
-/

/-- **DIRECTED PATH COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted directedPathCover_mem_NP :
    directedPathCoverDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
