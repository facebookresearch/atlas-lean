/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.OffDiag

/-!
# Maximal thresholded Kendall rank statistic

The two coordinates of a paired sample need not have the same scale. Only comparisons
within each coordinate enter the statistic.

Source: Shulei Wang, Ellen T. Arena, Kevin W. Eliceiri and Ming Yuan,
*Automated and Robust Quantification of Colocalization in Dual-Color Fluorescence
Microscopy: A Nonparametric Statistical Approach*, §II and §III.B, equation (5),
<https://doi.org/10.1109/TIP.2017.2763821>.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

namespace maximalThresholdedKendall

-- Tied order statistics may repeat a cutoff without changing the maximum.
def upperCutoffs {γ : Type*} [LinearOrder γ] (values : List γ) : List γ :=
  (values.mergeSort (fun x y ↦ decide (x ≤ y))).drop (values.length / 2 - 1)

-- The sign of x − y, using only order, so the score also works on ordinal data.
def orientation {γ : Type*} [LinearOrder γ] (x y : γ) : ℤ :=
  if x < y then -1 else if y < x then 1 else 0

-- Invalid cutoffs score strictly below every finite score, including negative scores.
noncomputable def atCutoff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (sample : List (α × β)) (t : α × β) : WithBot ℝ :=
  let kept := sample.filter fun p ↦ decide (t.1 ≤ p.1 ∧ t.2 ≤ p.2)
  if kept.length < 2 then ⊥ else
    let m : ℝ := kept.length
    let total : ℤ := (kept.offDiag.map fun (a, b) ↦
      orientation a.1 b.1 * orientation a.2 b.2).sum
    let tau := (total : ℝ) / (m * (m - 1))
    ↑(tau * Real.sqrt (9 * m * (m - 1) / (2 * (2 * m + 5))))

end maximalThresholdedKendall

open maximalThresholdedKendall in
/-- Maximum standardized Kendall score over the upper marginal order statistics of a paired
sample. In each coordinate the first cutoff has one-based rank `⌊n/2⌋`. Both cutoffs are
inclusive. At a retained sample size `m ≥ 2`, the mean sign product over ordered distinct
positions is multiplied by `√(9m(m−1)/(2(2m+5)))`. Ties contribute zero without removing
pairs from the denominator. A cutoff pair retaining fewer than two observations scores `⊥`
(negative infinity); the statistic is extended by `⊥` when the sample itself has size below two. -/
noncomputable def maximalThresholdedKendall {α β : Type*} [LinearOrder α] [LinearOrder β]
    (sample : List (α × β)) : WithBot ℝ :=
  if sample.length < 2 then ⊥ else
    let xs := upperCutoffs (sample.map Prod.fst)
    let ys := upperCutoffs (sample.map Prod.snd)
    ((xs.product ys).map fun t ↦ atCutoff sample t).foldr max ⊥

end MathlibExt.Probability.Statistics
