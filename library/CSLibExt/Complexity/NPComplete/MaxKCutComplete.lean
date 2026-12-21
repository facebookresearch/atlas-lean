/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaxKCutHardness
import CSLibExt.Complexity.NPComplete.MaxKCutMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM k-CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxKCut

/-- **MAXIMUM k-CUT is NP-complete.** The decision problem with the number of parts `k` included
in the input belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction. -/
public theorem maxKCut_npComplete : Cslib.Complexity.NPComplete maxKCutDec :=
  Cslib.Complexity.NPComplete.mk maxKCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maxKCut)

end MetaMathlibExt.Complexity.NPComplete.MaxKCut
