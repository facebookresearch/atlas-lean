/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KidneyExchangeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KidneyExchangeHardness
import CSLibExt.Complexity.NPComplete.KidneyExchangeMemNP

/-!
# KIDNEY EXCHANGE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

/-- **KIDNEY EXCHANGE is NP-complete:** the decision problem asking whether a perfect cycle cover
exists with cycle lengths at most the input bound `L` (rejecting `L < 3`) belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem kidneyExchange_npComplete :
    Cslib.Complexity.NPComplete kidneyExchangeDec :=
  Cslib.Complexity.NPComplete.mk kidneyExchange_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kidneyExchange)

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
