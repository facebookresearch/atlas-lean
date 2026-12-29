/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionMemNP
import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SERIAL BATCHING, WEIGHTED COMPLETION TIME is NP-complete

This module proves that the decision problem SERIAL BATCHING, WEIGHTED COMPLETION TIME is
NP-complete (`serialBatchingWeightedCompletion_npComplete`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

/-- **SERIAL BATCHING, WEIGHTED COMPLETION TIME is NP-complete.** The decision problem SERIAL
BATCHING, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem $L$ in NP has a
polynomial-time many-one reduction to it.

Source: Derived here from the repository page [SERIAL BATCHING, WEIGHTED COMPLETION TIME is
NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/scheduling/batch-scheduling/serial-batching-weighted-completion-np-c.md),
which credits [S. Albers and P. Brucker, *The complexity of one-machine batching
problems*][albers1993complexity] (not read; unverified), and [P. Baptiste and A. Jouglet, *On
minimizing total tardiness in a serial batching problem* (Table 1)][baptiste2001minimizing]
(not read; unverified). -/
public theorem serialBatchingWeightedCompletion_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete serialBatchingWeightedCompletionDec :=
  -- membership in NP, and NP-hardness carried from SAT along the reduction
  ⟨serialBatchingWeightedCompletion_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_serialBatchingWeightedCompletion⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
