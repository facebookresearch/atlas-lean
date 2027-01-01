/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TimetableDesignDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TimetableDesignMemNP
import CSLibExt.Complexity.NPComplete.TimetableDesignSatDecPolyManyOneRedTimetableDesign
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TIMETABLE DESIGN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

/-- **TIMETABLE DESIGN is NP-complete.** The decision problem over bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS19] TIMETABLE DESIGN.

Source: S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow
problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048. -/
public theorem timetableDesign_npComplete : Cslib.Complexity.NPComplete timetableDesignDec :=
  Cslib.Complexity.NPComplete.mk timetableDesign_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_timetableDesign)

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
