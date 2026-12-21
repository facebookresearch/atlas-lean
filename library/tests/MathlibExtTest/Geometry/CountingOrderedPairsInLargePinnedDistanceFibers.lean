/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CountingOrderedPairsInLargePinnedDistanceFibers
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Tests for counting ordered pairs in large pinned-distance fibers

For the real points `{-1, 0, 1}`, the distance-`1` fiber at `0` has size two, while each
endpoint has two fibers of size one. Thresholds one, two, and three give respectively six,
two, and zero ordered pairs. These tests compute the fiber sums using the sum formula.

Sources:
* [Mathlib, `Finset.card_eq_sum_card_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023).
* [Atlas, `distinctDistancesFrom`](https://github.com/facebookresearch/atlas-lean/blob/4c0f3fec8fbe595391443944eb3a072f798dca33/MathlibExt/Geometry/Metric.lean#L71-L75).
-/

@[expose] public section

namespace MathlibExtTest.Geometry.CountingOrderedPairsInLargePinnedDistanceFibers

open scoped Finset

open MathlibExt.Geometry.CountingOrderedPairsInLargePinnedDistanceFibersWanted

open Classical in
/-- Threshold one includes every ordered pair of distinct points. -/
public theorem threshold_one :
    let P : Finset ℝ := {-1, 0, 1}
    let F := fun (x : ℝ) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
    #(P.offDiag.filter fun pair => 1 ≤ (F pair.1 (dist pair.2 pair.1)).card) = 6 := by
  dsimp only
  rw [orderedPairsInLargePinnedDistanceFibers_card_eq_sum ({-1, 0, 1} : Finset ℝ) 1]
  norm_num [Real.dist_eq, Finset.erase_insert_of_ne, Finset.filter_insert,
    Finset.filter_singleton]

open Classical in
/-- Threshold two includes the two points at distance one from zero,
and excludes endpoint fibers. -/
public theorem threshold_two :
    let P : Finset ℝ := {-1, 0, 1}
    let F := fun (x : ℝ) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
    #(P.offDiag.filter fun pair => 2 ≤ (F pair.1 (dist pair.2 pair.1)).card) = 2 := by
  dsimp only
  rw [orderedPairsInLargePinnedDistanceFibers_card_eq_sum ({-1, 0, 1} : Finset ℝ) 2]
  norm_num [Real.dist_eq, Finset.erase_insert_of_ne, Finset.filter_insert,
    Finset.filter_singleton]

open Classical in
/-- Threshold three excludes every fiber of this three-point set. -/
public theorem threshold_three :
    let P : Finset ℝ := {-1, 0, 1}
    let F := fun (x : ℝ) (r : ℝ) => (P.erase x).filter fun y => dist y x = r
    #(P.offDiag.filter fun pair => 3 ≤ (F pair.1 (dist pair.2 pair.1)).card) = 0 := by
  dsimp only
  rw [orderedPairsInLargePinnedDistanceFibers_card_eq_sum ({-1, 0, 1} : Finset ℝ) 3]
  norm_num [Real.dist_eq, Finset.erase_insert_of_ne, Finset.filter_insert,
    Finset.filter_singleton]

end MathlibExtTest.Geometry.CountingOrderedPairsInLargePinnedDistanceFibers
