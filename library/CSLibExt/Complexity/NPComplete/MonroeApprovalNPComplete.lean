/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonroeApprovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MonroeApprovalMemNP
import CSLibExt.Complexity.NPComplete.MonroeApprovalSatDecPolyManyOneRedMonroeApproval
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MONROE MULTIWINNER (approval misrepresentation) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonroeApproval

/-- MONROE MULTIWINNER (approval misrepresentation) is NP-complete. -/
public theorem monroeApproval_npComplete : Cslib.Complexity.NPComplete monroeApprovalDec :=
  Cslib.Complexity.NPComplete.mk monroeApproval_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_monroeApproval)

end MetaMathlibExt.Complexity.NPComplete.MonroeApproval
