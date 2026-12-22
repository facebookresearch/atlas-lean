/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-!
# CONNECTED BIPARTITE SUBGRAPH belongs to NP

This module states the membership half of NP-completeness. The reduction from SAT,
`satDec_polyManyOneRed_connectedBipartiteSubgraph`, is proved in
`CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-- **CONNECTED BIPARTITE SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted connectedBipartiteSubgraph_mem_NP :
    connectedBipartiteSubgraphDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
