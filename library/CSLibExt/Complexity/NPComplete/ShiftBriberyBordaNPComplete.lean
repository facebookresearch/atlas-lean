/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaMemNP
import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaSatDecPolyManyOneRedShiftBriberyBorda
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SHIFT BRIBERY for Borda is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

/-- SHIFT BRIBERY for Borda is NP-complete. -/
public theorem shiftBriberyBorda_npComplete : Cslib.Complexity.NPComplete shiftBriberyBordaDec :=
  Cslib.Complexity.NPComplete.mk shiftBriberyBorda_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_shiftBriberyBorda)

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
