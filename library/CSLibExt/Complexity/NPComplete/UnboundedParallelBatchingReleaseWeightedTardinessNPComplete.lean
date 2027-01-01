/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessHardness
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: unbounded parallel batching with release dates and weighted tardiness
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

/-- Bounding total weighted tardiness in unbounded parallel batching with release dates is
NP-complete. -/
public theorem unboundedParallelBatchingReleaseWeightedTardiness_npComplete :
    Cslib.Complexity.NPComplete unboundedParallelBatchingReleaseWeightedTardinessDec :=
  Cslib.Complexity.NPComplete.mk unboundedParallelBatchingReleaseWeightedTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedTardiness)

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
