/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the SAT reduction to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i`

* The reduction gives NP-hardness, and with the membership proof NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

example : Cslib.Complexity.NPHard chainsUnitParallelBatchingWeightedCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_chainsUnitParallelBatchingWeightedCompletion

example : Cslib.Complexity.NPComplete chainsUnitParallelBatchingWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk chainsUnitParallelBatchingWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainsUnitParallelBatchingWeightedCompletion)

end CSLibExtTest.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionHardness
