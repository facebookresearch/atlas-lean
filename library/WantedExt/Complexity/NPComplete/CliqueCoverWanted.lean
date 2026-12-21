/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CliqueCover

/-!
# CLIQUE COVER belongs to NP

This module states membership in NP. The reduction from SAT,
`satDec_polyManyOneRed_cliqueCover`, is proved in `CSLibExt.Complexity.NPComplete.CliqueCover`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueCover

/-- **CLIQUE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted cliqueCover_mem_NP :
    cliqueCoverDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.CliqueCover
