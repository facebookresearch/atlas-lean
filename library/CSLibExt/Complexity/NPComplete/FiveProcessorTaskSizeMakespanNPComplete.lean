/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanSatDecPolyManyOneRedFiveProcessorTaskSizeMakespan
import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP

/-!
# FIVE-PROCESSOR SCHEDULING WITH TASK SIZES, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

/-- **FIVE-PROCESSOR SCHEDULING WITH TASK SIZES, MAKESPAN is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Source: J. Du and J. Y.-T. Leung, "Complexity of scheduling parallel task systems", SIAM Journal on
Discrete Mathematics 2 (1989), 473-487, doi:10.1137/0402042; P. Brucker and S. Knust, *Complexity
results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class
`pmpt_nop` (multiprocessor tasks on parallel processors, without preemption), entry
`P5|size_i|C_max`. -/
public theorem fiveProcessorTaskSizeMakespan_npComplete :
    Cslib.Complexity.NPComplete fiveProcessorTaskSizeMakespanDec :=
  Cslib.Complexity.NPComplete.mk fiveProcessorTaskSizeMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fiveProcessorTaskSizeMakespan)

end MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
