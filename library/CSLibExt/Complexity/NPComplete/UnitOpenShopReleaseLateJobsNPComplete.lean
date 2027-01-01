/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

/-- **UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS is NP-complete.** The decision problem
UNIT-TIME OPEN SHOP WITH RELEASE DATES, LATE JOBS belongs to NP, and every decision problem in NP
reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `O|p_ij=1;r_i|ΣU_i`. An instance gives a number `m ≥ 1` of
machines, jobs with release dates and due dates, each with one unit-time operation on every machine,
in any order, and a bound `K`. The question is whether some feasible schedule has at most `K` late
jobs. Numbers are written in binary, and bitstrings that decode to no well-formed instance are
no-instances.

Source: S. A. Kravchenko, "On the complexity of minimizing the number of late jobs in unit time open
shop", Discrete Applied Mathematics 100 (2000), 127-132, doi:10.1016/S0166-218X(99)00202-4 (the full
text was not available); recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and
S. Knust, *Complexity results for scheduling problems*, classes "Open-shop problems without
preemption" and "Open-shop problems with transportation delays" (University of Osnabrück), problem
`O|p_ij=1;r_i|ΣU_i`, credited to Kravchenko (1999). -/
public theorem unitOpenShopReleaseLateJobs_npComplete :
    Cslib.Complexity.NPComplete unitOpenShopReleaseLateJobsDec :=
  Cslib.Complexity.NPComplete.mk unitOpenShopReleaseLateJobs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitOpenShopReleaseLateJobs)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
