/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionChainsUnitSerialBatchingWeightedCompletionMemNP

/-!
# SERIAL BATCHING WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

/-- **SERIAL BATCHING WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: S. Albers and P. Brucker, "The complexity of one-machine batching problems", Discrete
Applied Mathematics 47 (1993), 87-107, doi:10.1016/0166-218X(93)90085-3
(`1|chains; pⱼ = 1; s-batch|∑ wⱼCⱼ`); P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004),
Sections 2.7 and 8.1 (the s-batching model) and the table of NP-hard single machine s-batching
problems; P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (serial batching problems). -/
public theorem chainsUnitSerialBatchingWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete chainsUnitSerialBatchingWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk chainsUnitSerialBatchingWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainsUnitSerialBatchingWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
