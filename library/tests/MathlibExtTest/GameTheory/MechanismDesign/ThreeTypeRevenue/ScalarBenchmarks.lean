/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue.ScalarBenchmarks
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue

open MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

-- Bundle bids do not distinguish the two ways of having exactly one high coordinate.
example : secondBundleBid (false, true) = secondBundleBid (true, false) := rfl

example (M : Item → ItemAuction) (hd : ∀ j, (M j).DSIC itemBidValue bitValue)
    (hi : ∀ j, (M j).IR itemBidValue bitValue) : separateAuctionRevenue M ≤ 97 / 32 :=
  separate_auction_le M hd hi

example (M : BundleAuction) (hd : M.DSIC firstBundleValue secondBundleValue)
    (hi : M.IR firstBundleValue secondBundleValue) : bundleAuctionRevenue M ≤ 97 / 32 :=
  bundle_auction_le M hd hi

example : (97 : ℝ) / 32 < physicalRevenue := by
  rw [physical_revenue]
  norm_num

example : physicalRevenue - 97 / 32 = 101 / 1024 := physical_gap

-- The named suprema over both benchmark classes, and their gaps to the physical mechanism.
example : srev = sSup separateRevenueSet ∧ brev = sSup bundleRevenueSet := ⟨rfl, rfl⟩

example : srev ≤ 97 / 32 ∧ brev ≤ 97 / 32 := ⟨srev_le, brev_le⟩

example : srev + 101 / 1024 ≤ physicalRevenue ∧ brev + 101 / 1024 ≤ physicalRevenue :=
  ⟨srev_add_le_physical, brev_add_le_physical⟩

example : srev < physicalRevenue ∧ brev < physicalRevenue := ⟨srev_lt_physical, brev_lt_physical⟩

-- The suprema are not vacuous: the zero auctions are in both classes, so both are at least `0`.
example : 0 ≤ srev := by
  simpa [separateAuctionRevenue, itemAuctionRevenue, ScalarAuction.zero, jointAverage, average_eq,
    secondAverage_eq] using separateAuctionRevenue_le_srev (fun _ ↦ .zero ItemBid Bool)
      (fun _ ↦ ScalarAuction.zero_dsic _ _) (fun _ ↦ ScalarAuction.zero_ir _ _)

example : 0 ≤ brev := by
  simpa [bundleAuctionRevenue, ScalarAuction.zero, jointAverage, average_eq, secondAverage_eq]
    using bundleAuctionRevenue_le_brev (.zero Bool (Fin 3)) (ScalarAuction.zero_dsic _ _)
      (ScalarAuction.zero_ir _ _)

-- A rival bid may be informative outside the independent law. For the first item, the rival
-- signals whether the first buyer is a low type. Its bit is still fair, but it is not independent.
private def signal : BuyerType → Bool
  | .high => false
  | _ => true

private def sells (a : ItemBid) (b : Bool) : Bool :=
  decide (a = .three) || (b && decide (a = .two))

private noncomputable def signalAuction : ItemAuction where
  alloc a b i := match i with
    | .first => indicator (sells a b)
    | .second => 0
  pay a b i := match i with
    | .first => indicator (sells a b) * (if b then 2 else 3)
    | .second => 0
  nonneg a b i := by
    cases i <;> cases a <;> cases b <;> norm_num [indicator, sells]
  capacity a b := by
    cases a <;> cases b <;> norm_num [indicator, sells]

private theorem signal_dsic : signalAuction.DSIC itemBidValue bitValue := by
  intro i θ r
  cases i
  · have h (a r' : ItemBid) (b : Bool) :
        itemBidValue a * signalAuction.alloc r' b .first - signalAuction.pay r' b .first ≤
          itemBidValue a * signalAuction.alloc a b .first - signalAuction.pay a b .first := by
      cases a <;> cases r' <;> cases b <;>
        norm_num [itemBidValue, signalAuction, indicator, sells]
    change itemBidValue (θ .first) * signalAuction.alloc
        (Function.update θ .first r .first) (Function.update θ .first r .second) .first -
        signalAuction.pay (Function.update θ .first r .first)
          (Function.update θ .first r .second) .first ≤ _
    simpa only [Function.update_self, Function.update_of_ne (by decide :
      Bidder.second ≠ Bidder.first)] using h (θ .first) r (θ .second)
  · exact le_rfl

private theorem signal_ir : signalAuction.IR itemBidValue bitValue := by
  intro a b
  cases a <;> cases b <;> norm_num [signalAuction, itemBidValue, indicator, sells]

example : average (fun t ↦ indicator (signal t)) = 1 / 2 := by
  norm_num [average_eq, signal, indicator]

-- For each fixed rival bit, the bound holds under the first buyer's marginal law (the payment is
-- `3/2` for either bit). Averaging those bounds as if the rival were independent fails under this
-- coupling: with the signal as the rival's report, the payment is `2`.
example (b : Bool) : average (fun t ↦ signalAuction.pay (firstItemBid .first t) b .first) ≤ 3 / 2 :=
  item_slice_le signalAuction signal_dsic signal_ir .first b

example (b : Bool) :
    average (fun t ↦ signalAuction.pay (firstItemBid .first t) b .first) = 3 / 2 := by
  cases b <;> norm_num [average_eq, signalAuction, firstItemBid, indicator, sells]

example : average (fun t ↦ signalAuction.pay (firstItemBid .first t) (signal t) .first) = 2 := by
  norm_num [average_eq, signalAuction, firstItemBid, signal, indicator, sells]

example : (3 : ℝ) / 2 <
    average (fun t ↦ signalAuction.pay (firstItemBid .first t) (signal t) .first) := by
  norm_num [average_eq, signalAuction, firstItemBid, signal, indicator, sells]

end MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue
