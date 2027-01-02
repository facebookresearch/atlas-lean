/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
import CSLibExt.Complexity.NPComplete.MinimumFillIn
import CSLibExt.Complexity.NPComplete.MinimumFillInMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

/-- **MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM
FILL-IN; Mihalis Yannakakis, "Computing the minimum fill-in is NP-complete" (1981). -/
public theorem minimumFillIn_npComplete :
    Cslib.Complexity.NPComplete minimumFillInDec :=
  Cslib.Complexity.NPComplete.mk minimumFillIn_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumFillIn)

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
