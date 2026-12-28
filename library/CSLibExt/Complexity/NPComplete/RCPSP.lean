/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.RCPSPDefs
import CSLibExt.Complexity.NPComplete.RCPSPHardness
import CSLibExt.Complexity.NPComplete.RCPSPMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Resource-constrained project scheduling is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

/-- **Resource-constrained project scheduling is NP-complete.** The decision problem `rcpspDec`
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BIN PACKING
(not read; unverified).

Source: Jacek Błażewicz, Jan Karel Lenstra, and Alexander H. G. Rinnooy Kan,
“Scheduling subject to resource constraints: classification and complexity”,
Discrete Applied Mathematics 5 (1983), 11-24 (classification) (not read; unverified). -/
public theorem rcpsp_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete rcpspDec :=
  ⟨rcpsp_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_rcpsp⟩

end MetaMathlibExt.Complexity.NPComplete.RCPSP
