/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.TotalDominatingSet
import CSLibExt.Complexity.NPComplete.TotalDominatingSetMemNP

/-!
# TOTAL DOMINATING SET is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

/-- **TOTAL DOMINATING SET is NP-complete.** The decision problem TOTAL DOMINATING SET on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it. -/
public theorem totalDominatingSet_npComplete : Cslib.Complexity.NPComplete totalDominatingSetDec :=
  Cslib.Complexity.NPComplete.mk totalDominatingSet_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalDominatingSet)

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
