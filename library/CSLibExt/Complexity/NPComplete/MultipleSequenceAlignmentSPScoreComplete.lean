/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreHardness
import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

/-- **MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) is NP-complete.**
The decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Elias (2006). -/
public theorem multipleSequenceAlignmentSPScore_npComplete :
    Cslib.Complexity.NPComplete multipleSequenceAlignmentSPScoreDec :=
  Cslib.Complexity.NPComplete.mk multipleSequenceAlignmentSPScore_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipleSequenceAlignmentSPScore)

end MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore
