/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Complexity.NPComplete.KemenyScoreMemNP

/-!
# KEMENY SCORE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScore

/-- **KEMENY SCORE is NP-complete.** The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Bartholdi, Tovey and Trick (1989); Dwork, Kumar, Naor and Sivakumar (2001), Theorem 11.
-/
public theorem kemenyScore_npComplete :
    Cslib.Complexity.NPComplete kemenyScoreDec :=
  Cslib.Complexity.NPComplete.mk kemenyScore_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kemenyScore)

end MetaMathlibExt.Complexity.NPComplete.KemenyScore
