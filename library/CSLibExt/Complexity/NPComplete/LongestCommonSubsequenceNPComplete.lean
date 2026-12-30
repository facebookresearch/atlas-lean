/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.LongestCommonSubsequence

/-!
# LONGEST COMMON SUBSEQUENCE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

/-- **LONGEST COMMON SUBSEQUENCE is NP-complete.** The decision problem LONGEST COMMON SUBSEQUENCE,
over binary strings and with the number of strings part of the input, belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON
SUBSEQUENCE; David Maier, "The complexity of some problems on subsequences and supersequences"
(1978). -/
public theorem longestCommonSubsequence_npComplete :
    Cslib.Complexity.NPComplete longestCommonSubsequenceDec :=
  Cslib.Complexity.NPComplete.mk longestCommonSubsequence_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_longestCommonSubsequence)

end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
