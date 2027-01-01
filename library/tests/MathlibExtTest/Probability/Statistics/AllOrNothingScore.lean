/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.AllOrNothingScore

/-!
# An all-or-nothing score: examples

* One part: the share of information is `1`, and for `ε = 1/100` the score is right with a
  probability between `ε` and `1 - ε` exactly for `1/100 ≤ p ≤ 99/100`; the largest slope in the
  log-odds is `1/4` at `p = 1/2`.
* Two parts at `p = 1/2`: the informations are `16/3` and `8`, and the share is `2/3`; the
  relative slope is `1` where `p² = 1/2`.
* The share for two parts grows from `2/3` at `p = 1/2` to `6/7` at `p = 3/4`, and three parts at
  `p = 1/2` keep only `3/7`.
-/

namespace MathlibExtTest.AllOrNothingScore

open MathlibExt.Probability.Statistics.AllOrNothingScore MeasureTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)

/-! ### One part -/

-- With one part the score keeps all the information.
example (p : ℝ) : informationShare 1 p = 1 := informationShare_properties.1 p

-- With one part and `ε = 1/100`, the score is between `ε` and `1 - ε` exactly for
-- `1/100 ≤ p ≤ 99/100`.
example : {p : ℝ | 0 ≤ p ∧ 1 / 100 ≤ p ^ 1 ∧ p ^ 1 ≤ 1 - 1 / 100} =
    Set.Icc (1 / 100) (99 / 100) := by
  have h := (all_or_nothing_window (H := 1) le_rfl (ε := 1 / 100) (by norm_num)
    (by norm_num)).2.2.1
  rw [h]
  norm_num

-- With one part the largest slope in the log-odds is `1/4`, at `p = 1/2`.
example : (1 : ℕ) * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 1 = 1 / 4 := by
  have h := ((all_or_nothing_logit 1).2.1 le_rfl).1
  norm_num at h ⊢

/-! ### Two parts -/

-- With two parts at `p = 1/2` the informations are `16/3` and `8`, and the share is `2/3`.
example : fisherInformation Measure.count (allOrNothingDensity 2) (1 / 2) = 16 / 3 ∧
    fisherInformation (Measure.pi fun _ : Fin 2 ↦ Measure.count) (partsDensity 2) (1 / 2) = 8 ∧
    informationShare 2 (1 / 2) = 2 / 3 := by
  obtain ⟨h1, h2, -⟩ := all_or_nothing_information (H := 2) (by norm_num)
    (p := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num
  · simp [informationShare, Finset.sum_range_succ]
    norm_num

-- With two parts, where `p² = 1/2` the relative slope is `1`.
example : Real.sqrt (1 / 2) * deriv (fun q : ℝ ↦ q ^ 2) (Real.sqrt (1 / 2)) = 1 := by
  have h := (all_or_nothing_window (H := 2) (by norm_num) (ε := 1 / 4) (by norm_num)
    (by norm_num)).2.2.2.2 (Real.sqrt (1 / 2)) (Real.sq_sqrt (by norm_num))
  rw [h]
  norm_num

/-! ### The share -/

-- The share for two parts grows from `2/3` at `p = 1/2` to `6/7` at `p = 3/4`.
example : informationShare 2 (1 / 2) < informationShare 2 (3 / 4) ∧
    informationShare 2 (3 / 4) = 6 / 7 := by
  refine ⟨(informationShare_properties.2.2.2.1 le_rfl) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num), ?_⟩
  simp [informationShare, Finset.sum_range_succ]
  norm_num

-- Three parts at `p = 1/2` keep `3/7`, less than the `2/3` of two parts.
example : informationShare 3 (1 / 2) = 3 / 7 ∧
    informationShare (2 + 1) (1 / 2) < informationShare 2 (1 / 2) := by
  refine ⟨?_, (informationShare_properties.2.1 (by norm_num) (by norm_num) (by norm_num)).2⟩
  simp [informationShare, Finset.sum_range_succ]
  norm_num

-- For two parts the share tends to `1` as `p → 1`.
example : Tendsto (informationShare 2) (𝓝 1) (𝓝 1) :=
  informationShare_properties.2.2.2.2.1 (by norm_num)

end MathlibExtTest.AllOrNothingScore
