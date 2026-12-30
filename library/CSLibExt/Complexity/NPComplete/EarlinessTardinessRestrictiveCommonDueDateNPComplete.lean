/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateSatDecPolyManyOneRedEarlinessTardinessRestrictiveCommonDueDate
import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateMemNP

/-!
# EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

/-- **EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE is NP-complete.** The decision problem
on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: N. G. Hall, W. Kubiak, and S. P. Sethi, "Earliness-tardiness scheduling problems, II:
deviation of completion times about a restrictive common due date", Operations Research 39 (1991),
847-856, doi:10.1287/opre.39.5.847; J. A. Hoogeveen and S. L. van de Velde, "Scheduling around a
small common due date", European Journal of Operational Research 55 (1991), 237-242,
doi:10.1016/0377-2217(91)90228-N (Theorem 3, with all weights equal to 1). -/
public theorem earlinessTardinessRestrictiveCommonDueDate_npComplete :
    Cslib.Complexity.NPComplete earlinessTardinessRestrictiveCommonDueDateDec :=
  Cslib.Complexity.NPComplete.mk earlinessTardinessRestrictiveCommonDueDate_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_earlinessTardinessRestrictiveCommonDueDate)

end MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
