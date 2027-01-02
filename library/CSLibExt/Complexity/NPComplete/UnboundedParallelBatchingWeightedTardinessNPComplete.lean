/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessHardness
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: unbounded parallel batching with weighted tardiness
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness

/-- Bounding total weighted tardiness in unbounded parallel batching without release dates is
NP-complete. -/
public theorem unboundedParallelBatchingWeightedTardiness_npComplete :
    Cslib.Complexity.NPComplete unboundedParallelBatchingWeightedTardinessDec :=
  Cslib.Complexity.NPComplete.mk unboundedParallelBatchingWeightedTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unboundedParallelBatchingWeightedTardiness)

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness
