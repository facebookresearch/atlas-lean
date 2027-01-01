/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanDefs
import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanPrecedenceTimeLagMakespanMemNP
import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanSatDecPolyManyOneRedPrecedenceTimeLagMakespan
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Makespan for unit jobs with precedence and a common time lag is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

/-- The decision problem of bounding the makespan of unit jobs on one machine with a common lag
on precedence constraints belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
J. Y.-T. Leung, O. Vornberger, and J. D. Witthoff, "On some variants of the bandwidth
minimization problem", SIAM Journal on Computing 13 (1984), 650-667, doi:10.1137/0213040 (the
directed separation problem is NP-complete for arbitrary `k`, with reductions to scheduling
problems).
V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in
scheduling complexity", European Journal of Operational Research 149 (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1.
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Single machine
problems with non-negative time-lags", which lists `1|prec(l); pᵢ = 1|C_max` as strongly NP-hard
with these two references. -/
public theorem precedenceTimeLagMakespan_npComplete :
    Cslib.Complexity.NPComplete precedenceTimeLagMakespanDec :=
  Cslib.Complexity.NPComplete.mk precedenceTimeLagMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceTimeLagMakespan)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan
