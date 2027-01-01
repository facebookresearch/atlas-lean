/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BattleshipsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BattleshipsHardness
import CSLibExt.Complexity.NPComplete.BattleshipsMemNP

/-!
# BATTLESHIPS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

/-- **BATTLESHIPS is NP-complete.** The decision problem BATTLESHIPS on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. Sevenster, "Battleships as decision problem", ICGA Journal 27 (2004), 142-149,
doi:10.3233/ICG-2004-27303. -/
public theorem battleships_npComplete : Cslib.Complexity.NPComplete battleshipsDec :=
  Cslib.Complexity.NPComplete.mk battleships_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_battleships)

end MetaMathlibExt.Complexity.NPComplete.Battleships
