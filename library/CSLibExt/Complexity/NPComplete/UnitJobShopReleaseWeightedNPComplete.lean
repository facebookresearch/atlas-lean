/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedHardness
import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedUnitJobShopReleaseWeightedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

## References

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
  Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- recorded in P. Brucker and S. Knust, "Complexity results for scheduling problems", table
  "Job-shop problems without preemption" (minimal NP-hard in the strong sense).
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

/-- The decision problem TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION
TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to
it. -/
public theorem unitJobShopReleaseWeighted_npComplete :
    Cslib.Complexity.NPComplete unitJobShopReleaseWeightedDec :=
  Cslib.Complexity.NPComplete.mk unitJobShopReleaseWeighted_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitJobShopReleaseWeighted)

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
