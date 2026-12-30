/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionHardness
import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

/-- **MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is NP-complete.** The
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Cilibrasi, van Iersel, Kelk and Tromp (2007), Section II. -/
public theorem minimumErrorCorrection_npComplete :
    Cslib.Complexity.NPComplete minimumErrorCorrectionDec :=
  Cslib.Complexity.NPComplete.mk minimumErrorCorrection_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumErrorCorrection)

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
