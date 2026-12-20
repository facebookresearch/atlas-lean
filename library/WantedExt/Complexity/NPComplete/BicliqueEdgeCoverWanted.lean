/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BICLIQUE EDGE COVER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BICLIQUE COVER.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

/-!
# BICLIQUE EDGE COVER is NP-complete

A bipartite graph (left vertices `0, …, L - 1`, right vertices `0, …, R - 1`) and a bound `K`.
The question is whether all edges can be covered by at most `K` complete bipartite subgraphs
(bicliques), each given by a left set and a right set with all cross pairs present as edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states membership in `Cslib.Complexity.NP`. The polynomial-time many-one reduction
from SAT is proved as `satDec_polyManyOneRed_bicliqueEdgeCover` in
`CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness`.
-/

/-- **BICLIQUE EDGE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted bicliqueEdgeCover_mem_NP :
    bicliqueEdgeCoverDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
