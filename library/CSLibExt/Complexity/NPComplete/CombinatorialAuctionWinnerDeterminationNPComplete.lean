/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership
import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationSatDecPolyManyOneRedCombinatorialAuctionWinnerDetermination

/-!
# COMBINATORIAL AUCTION WINNER DETERMINATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

/-- COMBINATORIAL AUCTION WINNER DETERMINATION is NP-complete for bids with nonnegative integer
prices.

Source: M. H. Rothkopf, A. Pekeč and R. M. Harstad, "Computationally manageable combinational
auctions", Management Science 44(8) (1998), 1131-1147, doi:10.1287/mnsc.44.8.1131. T. Sandholm,
"Algorithm for optimal winner determination in combinatorial auctions", Artificial Intelligence
135(1-2) (2002), 1-54, doi:10.1016/S0004-3702(01)00159-X. -/
public theorem combinatorialAuctionWinnerDetermination_npComplete :
    Cslib.Complexity.NPComplete combinatorialAuctionWinnerDeterminationDec :=
  Cslib.Complexity.NPComplete.mk combinatorialAuctionWinnerDetermination_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_combinatorialAuctionWinnerDetermination)

end MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination
