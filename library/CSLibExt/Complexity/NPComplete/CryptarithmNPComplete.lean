/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CryptarithmHardness
import CSLibExt.Complexity.NPComplete.CryptarithmMemNP

/-!
# CRYPTARITHM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

/-- **CRYPTARITHM is NP-complete.** The decision problem CRYPTARITHM on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: D. Eppstein, "On the NP-completeness of cryptarithms", ACM SIGACT News 18(3) (1987), 38-40,
doi:10.1145/24658.24662. -/
public theorem cryptarithm_npComplete : Cslib.Complexity.NPComplete cryptarithmDec :=
  Cslib.Complexity.NPComplete.mk cryptarithm_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cryptarithm)

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
