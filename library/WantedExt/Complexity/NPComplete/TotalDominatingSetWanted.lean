/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

/-!
# Membership of TOTAL DOMINATING SET in NP

The SAT reduction is proved in `CSLibExt.Complexity.NPComplete.TotalDominatingSet`.
-/

/-- **TOTAL DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted totalDominatingSet_mem_NP :
    totalDominatingSetDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
