/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionMemNP

/-!
# UNIT-TIME PARALLEL BATCHING WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

/-- **UNIT-TIME PARALLEL BATCHING WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and
S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54,
doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (the parallel batching model);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class
"Parallel batching problems" (`1|chains;p_i=1;p-batch;b<n|Σw_iC_i`); V. G. Timkovsky, "Identical
parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European
Journal of Operational Research 149 (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1
(`P2|p_i=1;chains|Σw_iC_i`, as recorded by Brucker and Knust, class "Parallel machine problems
without preemption", and by P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007),
Table 5.3). -/
public theorem chainsUnitParallelBatchingWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete chainsUnitParallelBatchingWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk chainsUnitParallelBatchingWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainsUnitParallelBatchingWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
