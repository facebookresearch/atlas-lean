/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsHardness
import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 2-DIMENSIONAL CONSECUTIVE SETS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

/-- 2-DIMENSIONAL CONSECUTIVE SETS is NP-complete. -/
public theorem twoDimensionalConsecutiveSets_npComplete :
    Cslib.Complexity.NPComplete twoDimensionalConsecutiveSetsDec :=
  Cslib.Complexity.NPComplete.mk twoDimensionalConsecutiveSets_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoDimensionalConsecutiveSets)

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets
