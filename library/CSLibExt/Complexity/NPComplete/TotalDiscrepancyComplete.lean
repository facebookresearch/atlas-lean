/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalDiscrepancyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TotalDiscrepancyHardness
import CSLibExt.Complexity.NPComplete.TotalDiscrepancyMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TOTAL DISCREPANCY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy

/-- **TOTAL DISCREPANCY is NP-complete.** The decision problem over bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey, R. E. Tarjan, and G. T. Wilfong, "One-processor scheduling with symmetric
earliness and tardiness penalties", Mathematics of Operations Research 13 (1988), 330-348,
doi:10.1287/moor.13.2.330 (Section 2.1, the Total Discrepancy decision problem is NP-complete).

Source: technical report version: "One-processor scheduling of tasks with preferred starting
times", Princeton University CS-TR-049-86 (1986). -/
public theorem totalDiscrepancy_npComplete : Cslib.Complexity.NPComplete totalDiscrepancyDec :=
  Cslib.Complexity.NPComplete.mk totalDiscrepancy_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalDiscrepancy)

end MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy
