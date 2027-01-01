/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionMemNP
import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionSatDecPolyManyOneRedTwoProcessorReleaseTotalCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

/-- **TWO PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete.** The
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `pqr_nop`
(parallel machine problems without preemption), entry `P2|r_i|ΣC_i` (minimal NP-hard in the
strong sense, justified by the single-machine problem).

Source: J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X
(`1|r_j|ΣC_j` is NP-hard in the strong sense). -/
public theorem twoProcessorReleaseTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete twoProcessorReleaseTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorReleaseTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorReleaseTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
