/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

/-!
# NP membership for DOMINATING SET on circle graphs

This module states the membership half of NP-completeness. The reduction from SAT is
`satDec_polyManyOneRed_dominatingSetCircleGraph` in
`CSLibExt.Complexity.NPComplete.DominatingSetCircleGraph`.
-/

/-- **DOMINATING SET on circle graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted dominatingSetCircleGraph_mem_NP :
    dominatingSetCircleGraphDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
