/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranRandomGraphs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for universality of Moran fixation on random graphs

* Row normalization on three vertices: with every raw weight `1`, the weights off the diagonal are
  `1/2` and those on it `0`; with every raw weight `0`, each vertex keeps the weight `1` on itself.
* The hypotheses of both universality theorems hold for the point mass at `1`, with `C₀ = 3`, so
  they apply to the complete graph with equal weights.
-/

namespace DomainsTest.Biology.Ecology.MoranRandomGraphs

open MeasureTheory Domains.Biology.Ecology.MoranRandomGraphs

example : normalizedWeights (fun _ : Fin 3 × Fin 3 => (1 : ℝ)) 0 1 = 1 / 2 := by
  norm_num [normalizedWeights]

example : normalizedWeights (fun _ : Fin 3 × Fin 3 => (1 : ℝ)) 1 1 = 0 := by
  norm_num [normalizedWeights]

example : normalizedWeights (fun _ : Fin 3 × Fin 3 => (0 : ℝ)) 2 2 = 1 := by
  norm_num [normalizedWeights]

private theorem dirac_neg : Measure.dirac (1 : ℝ) (Set.Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by norm_num)]

private theorem dirac_pos : 0 < Measure.dirac (1 : ℝ) (Set.Ioi 0) := by
  rw [Measure.dirac_apply_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)]
  exact one_pos

private theorem dirac_tail (x : ℝ) (hx : 0 < x) :
    Measure.dirac (1 : ℝ) (Set.Ioi x) ≤ ENNReal.ofReal (3 * Real.exp (-x ^ (1 / (3 : ℝ)))) := by
  rcases lt_or_ge x 1 with h | h
  · rw [Measure.dirac_apply_of_mem (Set.mem_Ioi.mpr h), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : x ^ (1 / (3 : ℝ)) ≤ 1 := Real.rpow_le_one hx.le h.le (by norm_num)
    have h2 : Real.exp (-1) ≤ Real.exp (-x ^ (1 / (3 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    linarith
  · rw [Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simpa using h)]
    exact zero_le

example := universality_normalized (μ := Measure.dirac (1 : ℝ)) dirac_neg dirac_pos
  (by norm_num) dirac_tail

example := universality_unnormalized (μ := Measure.dirac (1 : ℝ)) dirac_neg dirac_pos
  (by norm_num) dirac_tail

end DomainsTest.Biology.Ecology.MoranRandomGraphs
