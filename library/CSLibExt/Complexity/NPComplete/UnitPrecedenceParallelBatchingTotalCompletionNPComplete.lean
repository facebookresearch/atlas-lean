/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT-TIME PARALLEL BATCHING WITH PRECEDENCE, TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

/-- **UNIT-TIME PARALLEL BATCHING WITH PRECEDENCE, TOTAL COMPLETION TIME is NP-complete.** The
decision problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction. -/
public theorem unitPrecedenceParallelBatchingTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete unitPrecedenceParallelBatchingTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk unitPrecedenceParallelBatchingTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitPrecedenceParallelBatchingTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
