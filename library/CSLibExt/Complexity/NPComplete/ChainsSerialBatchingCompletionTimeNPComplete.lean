/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP

/-!
# SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

/-- **SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: S. Albers and P. Brucker, "The complexity of one-machine batching problems", Discrete
Applied Mathematics 47 (1993), 87-107, doi:10.1016/0166-218X(93)90085-3 (`1|chains; s-batch|∑ Cᵢ`);
P. Brucker, *Scheduling Algorithms*, 5th edition, Springer (2007), Sections 2.7 and 8.1 (the single
machine s-batching model) and Table 8.2 (NP-hard serial batching problems). -/
public theorem chainsSerialBatchingCompletionTime_npComplete :
    Cslib.Complexity.NPComplete chainsSerialBatchingCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk chainsSerialBatchingCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainsSerialBatchingCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
