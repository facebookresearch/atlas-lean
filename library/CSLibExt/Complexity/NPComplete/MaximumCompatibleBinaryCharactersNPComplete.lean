/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersHardness
import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM COMPATIBLE CHARACTER SET for binary characters is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

/-- **MAXIMUM COMPATIBLE CHARACTER SET for binary characters is NP-complete.** The decision problem
MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Day and Sankoff state the problem for a positive threshold; the language here also accepts $K = 0$
on well-formed input, by selecting no characters.

Source: Day and Sankoff (1986); Estabrook, Johnson and McMorris (1976). -/
public theorem maximumCompatibleBinaryCharacters_npComplete :
    Cslib.Complexity.NPComplete maximumCompatibleBinaryCharactersDec :=
  Cslib.Complexity.NPComplete.mk maximumCompatibleBinaryCharacters_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumCompatibleBinaryCharacters)

end MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters
