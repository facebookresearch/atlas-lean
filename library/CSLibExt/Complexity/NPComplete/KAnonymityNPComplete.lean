/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KAnonymityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KAnonymityHardness
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP

/-!
# k-ANONYMITY (entry suppression) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KAnonymity

/-- **k-ANONYMITY with entry suppression is NP-complete.** With `k` and the suppression budget
both part of the input, this decision problem belongs to NP and every decision problem in NP
has a polynomial-time many-one reduction to it.

Source: Meyerson and Williams (2004), Theorem 3.1. -/
public theorem kAnonymity_npComplete : Cslib.Complexity.NPComplete kAnonymityDec :=
  Cslib.Complexity.NPComplete.mk kAnonymity_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kAnonymity)

end MetaMathlibExt.Complexity.NPComplete.KAnonymity
