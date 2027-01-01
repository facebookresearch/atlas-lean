/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainGraphCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChainGraphCompletion
import CSLibExt.Complexity.NPComplete.ChainGraphCompletionMemNP

/-!
# CHAIN GRAPH COMPLETION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

/-- **CHAIN GRAPH COMPLETION is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. Yannakakis, "Computing the minimum fill-in is NP-complete", SIAM Journal on Algebraic
and Discrete Methods 2 (1981), 77-79, doi:10.1137/0602010. A. Natanzon, R. Shamir and R. Sharan,
"Complexity classification of some edge modification problems", Discrete Applied Mathematics 113
(2001), 109-128, doi:10.1016/S0166-218X(00)00391-7, Section 3.1. -/
public theorem chainGraphCompletion_npComplete :
    Cslib.Complexity.NPComplete chainGraphCompletionDec :=
  Cslib.Complexity.NPComplete.mk chainGraphCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainGraphCompletion)

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
