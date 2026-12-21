/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness
import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

open Cslib.Complexity (NPComplete NPHard)

/-- **SHORTEST COMMON SUPERSEQUENCE is NP-complete.** The decision problem over binary
strings belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: K.-J. Räihä and E. Ukkonen, *The shortest common supersequence problem over binary
alphabet is NP-complete*, Theoretical Computer Science 16 (1981), pp. 187–198
(not read; unverified). -/
public theorem shortestCommonSupersequence_npComplete :
    NPComplete shortestCommonSupersequenceDec :=
  NPComplete.mk shortestCommonSupersequence_mem_NP
    (NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_shortestCommonSupersequence)

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
