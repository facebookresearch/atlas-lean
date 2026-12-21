/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

/-!
# SIMPLE ASSEMBLY LINE BALANCING: membership in NP

The reduction from SAT is `satDec_polyManyOneRed_simpleAssemblyLineBalancing`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

/-- **SIMPLE ASSEMBLY LINE BALANCING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted simpleAssemblyLineBalancing_mem_NP :
    simpleAssemblyLineBalancingDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
