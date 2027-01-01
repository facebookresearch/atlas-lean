/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineHardness
import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TSP WITH RELEASE TIMES AND DEADLINES ON A LINE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine

/-- **TSP WITH RELEASE TIMES AND DEADLINES ON A LINE is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: J. N. Tsitsiklis, "Special cases of traveling salesman and repairman problems with time
windows", Networks 22(3) (1992), 263-282, doi:10.1002/net.3230220305, Theorem 2. -/
public theorem tspReleaseDeadlinesOnLine_npComplete :
    Cslib.Complexity.NPComplete tspReleaseDeadlinesOnLineDec :=
  Cslib.Complexity.NPComplete.mk tspReleaseDeadlinesOnLine_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tspReleaseDeadlinesOnLine)

end MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine
