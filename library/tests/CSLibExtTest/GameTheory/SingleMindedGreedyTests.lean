/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.SingleMindedGreedy

/-!
# Greedy single-minded allocation regressions

The allocation examples run the scan over exact rational bids. Other examples check ranking
keys, occupied goods, first blockers, report changes, and welfare accounting. The packing examples
relate the same winners to the generic set-packing algorithm, including ties and signed bids.
-/

open Cslib.GameTheory.SingleMinded

namespace SingleMindedGreedyTests

/-! ### Disjoint triple: everyone wins -/

private def disjReq : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
private def disjBid : Fin 3 → ℚ := ![1, 5, 3]

example : scanOrder disjReq disjBid (List.finRange 3) = [1, 2, 0] := by decide +kernel
example : winners disjReq disjBid (List.finRange 3) = [1, 2, 0] := by decide +kernel
example : greedyWelfare disjReq disjBid (List.finRange 3) = 9 := by decide +kernel

/-! ### Goods occupied before the scan -/

-- Even the first bidder can be rejected when its good is already occupied.
example : scanFrom disjReq ({0} : Finset (Fin 3)) [0] = [] ∧
    scanFrom disjReq ∅ [0] = [0] := by decide +kernel

-- Bidder 1 wins in the prefix. In the suffix, good 0 is still occupied from the start,
-- good 1 is occupied by the prefix winner, and good 2 is free.
example : scanFrom disjReq {0} ([1] ++ [0, 1, 2]) = [1, 2] ∧
    scanFrom disjReq ({0} ∪ goods disjReq [1]) [0, 1, 2] = [2] := by decide +kernel

/-! ### Ranked insertion inserts once; it does not sort -/

private def insReq : Fin 3 → Finset (Fin 1) := ![{0}, {0}, {0}]
private def insBid : Fin 3 → ℚ := ![1, 3, 2]

/-- Inserting bidder `2` (bid `2`) into the unsorted list `[0, 1]` (bids `1, 3`) places it
before the first bidder it outranks, giving `[2, 0, 1]`, not the sorted `[1, 2, 0]`. -/
example : rankInsert insReq insBid 2 [0, 1] = [2, 0, 1] ∧
    scanOrder insReq insBid [2, 0, 1] = [1, 2, 0] := by decide +kernel

/-! ### Overlapping triple: a chain `{0,1}, {1,2}, {2,3}` -/

private def chainReq : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

/-- The middle request ranks first and blocks both neighbours. -/
private def chainBid₁ : Fin 3 → ℚ := ![2, 3, 2]
example : winners chainReq chainBid₁ (List.finRange 3) = [1] := by decide +kernel
example : greedyWelfare chainReq chainBid₁ (List.finRange 3) = 3 := by decide +kernel

/-- The ends rank first; both win and block the middle. -/
private def chainBid₃ : Fin 3 → ℚ := ![3, 2, 3]
example : scanOrder chainReq chainBid₃ (List.finRange 3) = [0, 2, 1] := by decide +kernel
example : winners chainReq chainBid₃ (List.finRange 3) = [0, 2] := by decide +kernel

/-- The first blocking winner of the rejected middle bidder is the first end. -/
example : firstBlocker chainReq (scanOrder chainReq chainBid₃ (List.finRange 3)) 1 = some 0 := by
  decide +kernel

/-! ### The highest bid need not win -/

/-- Bidder `0` bids `10` on all four goods (key `100 / 4 = 25`); bidder `1` bids `6` on one good
(key `36`), ranks first and blocks it. -/
private def bigReq : Fin 2 → Finset (Fin 4) := ![{0, 1, 2, 3}, {0}]
private def bigBid : Fin 2 → ℚ := ![10, 6]
example : winners bigReq bigBid (List.finRange 2) = [1] := by decide +kernel
example : greedyWelfare bigReq bigBid (List.finRange 2) = 6 := by decide +kernel

/-! ### Square-root ranking is not density ranking -/

/-- Bidder `0`: bid `3` on one good (density `3`, key `9`). Bidder `1`: bid `5` on two goods
(density `5/2`, key `25/2`). Density would accept bidder `0`; the LOS ranking accepts `1`. -/
private def sqReq : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
private def sqBid : Fin 2 → ℚ := ![3, 5]
example : winners sqReq sqBid (List.finRange 2) = [1] := by decide +kernel
example : sqBid 1 / (sqReq 1).card < sqBid 0 / (sqReq 0).card := by decide +kernel
example : Outranks sqReq sqBid 1 0 ∧ ¬Outranks sqReq sqBid 0 1 := by decide +kernel

/-- The comparison is the integer cross-multiplication `b₀|b₀| · |S₁|` vs `b₁|b₁| · |S₀|`. -/
example : rankKey sqReq sqBid 0 ≤ rankKey sqReq sqBid 1 ↔ (3 * 3 * 2 : ℚ) ≤ 5 * 5 * 1 := by
  rw [rankKey_le_rankKey_iff_mul (by decide) (by decide)]
  simp [sqReq, sqBid]

/-! ### Ties follow the fixed priority -/

/-- Two bidders with equal keys `2` (bid `2` on two goods each) and overlapping requests: the
one earlier in `order` wins. -/
private def tieReq : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
private def tieBid : Fin 2 → ℚ := ![2, 2]
example : winners tieReq tieBid [0, 1] = [0] := by decide +kernel
example : winners tieReq tieBid [1, 0] = [1] := by decide +kernel

/-! ### Course example: whole bundle `6` against singletons `4`, `4` -/

/-- Goods `a, b`; bidder `0` bids `6` on `{a, b}` (key `18`), bidders `1, 2` bid `4` on `{a}`
and `{b}` (key `16`). The whole bundle wins. -/
private def capReq : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, {1}]
private def capBid : Fin 3 → ℚ := ![6, 4, 4]
example : winners capReq capBid (List.finRange 3) = [0] := by decide +kernel
example : greedyWelfare capReq capBid (List.finRange 3) = 6 := by decide +kernel
example : allocation capReq capBid (List.finRange 3) 1 = ∅ := by decide +kernel
example : allocation capReq capBid (List.finRange 3) 0 = {0, 1} := by decide +kernel

/-- Run without the whole-bundle bidder: both singletons win. -/
example : winners capReq capBid ((List.finRange 3).erase 0) = [1, 2] := by decide +kernel

/-- Removing bidder `0` deletes it from the scan order, as `scanOrder_erase` proves in general. -/
example : scanOrder capReq capBid ((List.finRange 3).erase 0) =
    (scanOrder capReq capBid (List.finRange 3)).erase 0 :=
  scanOrder_erase capReq capBid (List.nodup_finRange 3) 0

/-! ### The run without a bidder needs distinct bidders -/

private def dupReq : Fin 2 → Finset (Fin 1) := ![{0}, {0}]
private def dupBid : Fin 2 → ℚ := ![1, 2]

/-- With distinct bidders the run without bidder `0` ignores its report. -/
example : winners (Function.update dupReq 0 {0}) (Function.update dupBid 0 5) ([0, 1].erase 0) =
    winners dupReq dupBid ([0, 1].erase 0) :=
  winners_erase_update dupReq dupBid (by decide) 0 {0} 5

example : winners (Function.update dupReq 0 {0}) (Function.update dupBid 0 5) ([0, 1].erase 0) =
    [1] := by decide +kernel

/-- With bidder `0` listed twice, `[0, 1, 0].erase 0 = [1, 0]` still contains it, and raising its
bid from `1` to `5` changes the winners from `[1]` to `[0]`. -/
example : winners dupReq dupBid ([0, 1, 0].erase 0) = [1] := by decide +kernel
example : winners (Function.update dupReq 0 {0}) (Function.update dupBid 0 5) ([0, 1, 0].erase 0) =
    [0] := by decide +kernel

/-! ### The same scan as greedy set packing

The `GreedySetPacking` side is evaluated through the proved equalities with the scan. -/

open Cslib.Algorithms.Lean.Approximation in
/-- The course market: the whole bundle wins alone under both formulations. -/
example : GreedySetPacking.greedyByList capReq (rankKey capReq capBid) = [0] ∧
    GreedySetPacking.greedyPacking capReq capBid = {0} := by
  rw [← winners_finRange, ← winners_finRange_toFinset_eq_greedyPacking capReq
    (show ∀ i, 0 ≤ capBid i by decide +kernel)]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- A rejected bidder is charged to an outranking winner through `greedyBy_charge`: bidder `1`
is blocked by bidder `0`. -/
example : ∃ w ∈ winners capReq capBid (List.finRange 3), ¬Disjoint (capReq 1) (capReq w) ∧
    Outranks capReq capBid w 1 ∧ [w, 1].Sublist (scanOrder capReq capBid (List.finRange 3)) :=
  blocker_outranks capReq capBid _ (List.mem_finRange 1) (by decide +kernel)

/-- Signed bids: `-3` and `1` on the same good. -/
private def signReq : Fin 2 → Finset (Fin 1) := ![{0}, {0}]
private def signBid : Fin 2 → ℚ := ![-3, 1]

open Cslib.Algorithms.Lean.Approximation in
/-- With the key `rankKey` the negative bid ranks last and bidder `1` wins; with the key
`sqrtDensityKey` of `greedyPacking` the bid `-3` ranks like `3`, and bidder `0` wins. -/
example : GreedySetPacking.greedyByList signReq (rankKey signReq signBid) = [1] ∧
    GreedySetPacking.greedyByList signReq (GreedySetPacking.sqrtDensityKey signReq signBid) =
      [0] := by
  rw [← winners_finRange, greedyByList_sqrtDensityKey_eq_winners_abs]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- An empty request has key `0` and is disjoint from everything, so it is accepted. -/
private def emptyReq : Fin 2 → Finset (Fin 1) := ![∅, {0}]
private def emptyBid : Fin 2 → ℚ := ![5, 1]

/-- A negative bid on an empty request has key zero, not a strictly negative key. It ties a
zero bid on a nonempty request, so the original priority order survives. -/
example : rankKey emptyReq (![-3, 0] : Fin 2 → ℚ) 0 = 0 ∧
    rankKey emptyReq (![-3, 0] : Fin 2 → ℚ) 1 = 0 ∧
    scanOrder emptyReq (![-3, 0] : Fin 2 → ℚ) [0, 1] = [0, 1] := by decide +kernel

open Cslib.Algorithms.Lean.Approximation in
example : GreedySetPacking.greedyByList emptyReq (rankKey emptyReq emptyBid) = [1, 0] := by
  rw [← winners_finRange]
  decide +kernel

open Cslib.Algorithms.Lean.Approximation in
/-- A duplicated bidder: on `[0, 1, 0]` the reindexed packing scan accepts position `1`, which
maps back to bidder `1`; the later copy of bidder `0` is rejected. -/
example : winners dupReq dupBid [0, 1, 0] =
      (GreedySetPacking.greedyByList (dupReq ∘ [0, 1, 0].get)
        (rankKey dupReq dupBid ∘ [0, 1, 0].get)).map [0, 1, 0].get ∧
    winners dupReq dupBid [0, 1, 0] = [1] :=
  ⟨winners_eq_map_greedyByList dupReq dupBid _, by decide +kernel⟩

/-! ### Welfare decomposition and the empty market -/

/-- One unit bid `9` at price `2`: welfare `9`, utility `7`, revenue `2`. -/
example : welfare (fun _ : Fin 1 => (9 : ℚ)) Finset.univ =
    ∑ i : Fin 1, ((fun _ => (9 : ℚ)) i - (fun _ => (2 : ℚ)) i) + ∑ _i : Fin 1, (2 : ℚ) :=
  welfare_eq_sum_utility_add_revenue _ (fun _ => 2) _

example : welfare (fun _ : Fin 1 => (9 : ℚ)) Finset.univ = 9 := by decide +kernel

/-- No bidders: no winners and zero welfare, with no division by zero. -/
example : winners (fun _ : Fin 0 => (∅ : Finset (Fin 1))) (fun _ => (0 : ℚ)) [] = [] := rfl
example : greedyWelfare (fun _ : Fin 0 => (∅ : Finset (Fin 1))) (fun _ => (0 : ℚ)) [] = 0 := rfl

end SingleMindedGreedyTests
