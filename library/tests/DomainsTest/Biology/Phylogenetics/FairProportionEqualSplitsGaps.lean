/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps

/-! # Tests for the extremal gaps between Fair Proportion and Equal Splits

The extremal-gap theorems at small numbers of taxa: the ratio bounds with three, four and five
taxa (with and without the molecular clock condition), the total-length bounds with five and six
taxa, and the longest-edge bounds with four taxa. Each least upper bound is also probed from below
with `IsLUB.exists_between`: some tree reaches above any smaller number.
-/

namespace DomainsTest.Biology.Phylogenetics.FairProportionEqualSplitsGaps

open Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps
open WantedExt.Biology.PhylogeneticShapleyWanted

/-- With four taxa, `FP / ES` has least upper bound `2 ^ 2 / 3 = 4 / 3`. -/
private theorem isLUB_four_taxa : IsLUB (gapValues 4 (fun _ _ _ => True) (· / ·)) (4 / 3) := by
  convert (isLUB_fairProportion_div_equalSplits 4 (by norm_num)).1 using 1
  norm_num

/-- Some tree with four taxa and positive edge lengths has `FP / ES > 13 / 10`. -/
example : ∃ r ∈ gapValues 4 (fun _ _ _ => True) (· / ·), 13 / 10 < r := by
  obtain ⟨r, hr, h, -⟩ := isLUB_four_taxa.exists_between (by norm_num : (13 / 10 : ℝ) < 4 / 3)
  exact ⟨r, hr, h⟩

/-- The bound `4 / 3` with four taxa stays under the molecular clock condition. -/
example : IsLUB (gapValues 4 (fun G label length =>
    ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· / ·)) (4 / 3) := by
  convert (isLUB_fairProportion_div_equalSplits 4 (by norm_num)).2 using 1
  norm_num

/-- With three taxa, both ratios have least upper bound `1`. -/
example : IsLUB (gapValues 3 (fun _ _ _ => True) (· / ·)) 1 ∧
    IsLUB (gapValues 3 (fun _ _ _ => True) (fun x y => y / x)) 1 := by
  constructor
  · convert (isLUB_fairProportion_div_equalSplits 3 le_rfl).1 using 1
    norm_num
  · convert (isLUB_equalSplits_div_fairProportion 3 le_rfl).1 using 1
    norm_num

/-- With five taxa, `ES / FP` has least upper bound `(5 - 1) / 2 = 2`, so some tree has
`ES / FP > 19 / 10`. -/
example : ∃ r ∈ gapValues 5 (fun _ _ _ => True) (fun x y => y / x), 19 / 10 < r := by
  have h : IsLUB (gapValues 5 (fun _ _ _ => True) (fun x y => y / x)) 2 := by
    convert (isLUB_equalSplits_div_fairProportion 5 (by norm_num)).1 using 1
    norm_num
  obtain ⟨r, hr, h, -⟩ := h.exists_between (by norm_num : (19 / 10 : ℝ) < 2)
  exact ⟨r, hr, h⟩

/-- With six taxa and total length `80`, `FP - ES` has least upper bound `11`. -/
example : IsLUB (gapValues 6 (fun G label length => rootedPD G label length Set.univ = 80)
    (· - ·)) 11 := by
  convert (isLUB_fairProportion_sub_equalSplits_totalLength (L := 80) (by norm_num)).2.2.2.2 6
    le_rfl using 1
  norm_num

/-- With five taxa and total length `8`, `FP - ES` has least upper bound `1`, and `ES - FP` has
least upper bound `(1 / 2 - 1 / 4) 8 = 2`. -/
example : IsLUB (gapValues 5 (fun G label length => rootedPD G label length Set.univ = 8)
      (· - ·)) 1 ∧
    IsLUB (gapValues 5 (fun G label length => rootedPD G label length Set.univ = 8)
      (fun x y => y - x)) 2 := by
  constructor
  · convert (isLUB_fairProportion_sub_equalSplits_totalLength (L := 8) (by norm_num)).2.2.2.1
      using 1
    norm_num
  · convert isLUB_equalSplits_sub_fairProportion_totalLength (L := 8) (by norm_num) 5
      (by norm_num) using 1
    norm_num

/-- With four taxa and longest edge `1`, the largest value of `FP - ES` is
`(1 - 1) + (1 / 2 - 1 / 2) + (1 / 3 - 1 / 4) = 1 / 12`. -/
example : IsGreatest (gapValues 4 (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ 1) ∧
    ∃ u v, G.Adj u v ∧ length u v = 1) (· - ·)) (1 / 12) := by
  convert isGreatest_fairProportion_sub_equalSplits_maxLength one_pos 4 (by norm_num) using 1
  norm_num [Finset.sum_range_succ]

/-- With four taxa and longest edge `1`, `ES - FP` stays below `1`. -/
example : ∀ r ∈ gapValues 4 (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ 1) ∧
    ∃ u v, G.Adj u v ∧ length u v = 1) (fun x y => y - x), r < 1 := by
  obtain ⟨Δ, hΔ, hlt⟩ := exists_isLUB_equalSplits_sub_fairProportion_maxLength_lt one_pos 4
    (by norm_num)
  exact fun r hr => lt_of_le_of_lt (hΔ.1 hr) hlt

end DomainsTest.Biology.Phylogenetics.FairProportionEqualSplitsGaps
