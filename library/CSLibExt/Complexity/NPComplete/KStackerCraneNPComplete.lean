/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KStackerCraneDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KStackerCraneHardness
import CSLibExt.Complexity.NPComplete.KStackerCraneMemNP

/-!
# K-STACKER CRANE PROBLEM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

/-- **K-STACKER CRANE PROBLEM is NP-complete:** the decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem kStackerCrane_npComplete :
    Cslib.Complexity.NPComplete kStackerCraneDec :=
  Cslib.Complexity.NPComplete.mk kStackerCrane_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kStackerCrane)

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
