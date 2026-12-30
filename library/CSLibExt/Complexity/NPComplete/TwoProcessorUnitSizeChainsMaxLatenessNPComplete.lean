/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR UNIT TASKS WITH SIZES AND CHAINS, MAXIMUM LATENESS is NP-complete

## References

- P. Brucker, S. Knust, D. Roper and Y. Zinder, "Scheduling UET task systems with concurrency on
  two parallel identical processors", Mathematical Methods of Operations Research 52 (2000),
  369-387, doi:10.1007/s001860000089.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
  class "Multiprocessor task problems with parallel processors" (`P2|chains;p_i=1;size_i|L_max`,
  minimal NP-hard in the strong sense, citing Brucker et al. 2000; the class page defines the
  model: each task `i` requires `size_i` of the `m` identical processors during its processing).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

/-- The decision problem TWO-PROCESSOR UNIT TASKS WITH SIZES AND CHAINS, MAXIMUM LATENESS belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem twoProcessorUnitSizeChainsMaxLateness_npComplete :
    Cslib.Complexity.NPComplete twoProcessorUnitSizeChainsMaxLatenessDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorUnitSizeChainsMaxLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
