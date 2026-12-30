/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BanksWinnerDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.BanksWinnerHardness
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP

/-!
# BANKS WINNER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BanksWinner

/-- BANKS WINNER is NP-complete for tournaments.

Source: G. J. Woeginger, "Banks winners in tournaments are difficult to recognize", Social
Choice and Welfare 20 (2003), 523-528, doi:10.1007/s003550200197. F. Brandt, F. Fischer and P.
Harrenstein, "Recognizing members of the tournament equilibrium set is NP-hard", arXiv:0711.2961
(2007), Definition 1 and Section 4. -/
public theorem banksWinner_npComplete :
    Cslib.Complexity.NPComplete banksWinnerDec :=
  Cslib.Complexity.NPComplete.mk banksWinner_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_banksWinner)

end MetaMathlibExt.Complexity.NPComplete.BanksWinner
