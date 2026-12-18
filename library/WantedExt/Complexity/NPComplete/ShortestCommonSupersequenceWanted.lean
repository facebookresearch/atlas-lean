/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHORTEST COMMON SUPERSEQUENCE is NP-complete

Source:
K.-J. Räihä and E. Ukkonen, "The shortest common supersequence problem over binary alphabet is
NP-complete", Theoretical Computer Science 16 (1981), 187-198. (D. Maier, "The complexity of
some problems on subsequences and supersequences", JACM 25 (1978), 322-336, proves SCS only for
a five-symbol alphabet; the binary case is Räihä-Ukkonen.)
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

/-!
# SHORTEST COMMON SUPERSEQUENCE belongs to NP

This module states membership in NP. The reduction from SAT is proved in
`CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness`.
-/

/-- **SHORTEST COMMON SUPERSEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted shortestCommonSupersequence_mem_NP :
    shortestCommonSupersequenceDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
