/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsHardness
import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TIMETABLE DESIGN WITH THREE PERIODS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

/-- **TIMETABLE DESIGN WITH THREE PERIODS is NP-complete.** The decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 243, problem [SS19] TIMETABLE DESIGN, comment.

Source: S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow
problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (the reference Garey
and Johnson give for [SS19]). -/
public theorem timetableDesignThreePeriods_npComplete :
    Cslib.Complexity.NPComplete timetableDesignThreePeriodsDec :=
  Cslib.Complexity.NPComplete.mk timetableDesignThreePeriods_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_timetableDesignThreePeriods)

end MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods
