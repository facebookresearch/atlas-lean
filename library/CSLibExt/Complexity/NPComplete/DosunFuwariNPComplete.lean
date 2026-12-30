/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DosunFuwariDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DosunFuwariHardness
import CSLibExt.Complexity.NPComplete.DosunFuwariMemNP

/-!
# DOSUN-FUWARI is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DosunFuwari

/-- **DOSUN-FUWARI is NP-complete.** The decision problem DOSUN-FUWARI on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: C. Iwamoto and T. Ibusuki, "Dosun-Fuwari is NP-complete", Journal of Information Processing
26 (2018), 358-361, doi:10.2197/ipsjjip.26.358. -/
public theorem dosunFuwari_npComplete : Cslib.Complexity.NPComplete dosunFuwariDec :=
  Cslib.Complexity.NPComplete.mk dosunFuwari_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dosunFuwari)

end MetaMathlibExt.Complexity.NPComplete.DosunFuwari
