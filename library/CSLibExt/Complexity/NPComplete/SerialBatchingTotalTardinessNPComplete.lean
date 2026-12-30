/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: serial batching with total tardiness
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

/-- The total tardiness decision problem for serial batching is NP-complete. -/
public theorem serialBatchingTotalTardiness_npComplete :
    Cslib.Complexity.NPComplete serialBatchingTotalTardinessDec :=
  Cslib.Complexity.NPComplete.mk serialBatchingTotalTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_serialBatchingTotalTardiness)

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
