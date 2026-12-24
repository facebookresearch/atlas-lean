/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ZChannelOptimalBiasMonotone
import Mathlib.Tactic.Linarith

open Set InformationTheory

private noncomputable def optimalBias (x : ℝ) :=
  1 / ((1-x)*(1+Real.exp (Real.binEntropy x/(1-x))))

example {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hb : 1 / 2 < b) (hb' : b < 1) :
    2 / 5 < optimalBias a ∧ optimalBias b < 2 / 5 := by
  have hhalf : optimalBias (1 / 2) = 2 / 5 := by
    have hH : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
      simpa only [one_div] using Real.binEntropy_two_inv
    have hratio : Real.binEntropy (1 / 2 : ℝ) / (1 - 1 / 2) =
        Real.log 2 + Real.log 2 := by rw [hH]; ring
    unfold optimalBias
    rw [hratio, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hm := z_channel_optimal_bias_monotone.1
  have hc : (1 / 2 : ℝ) ∈ Ico 0 1 := by constructor <;> norm_num
  constructor
  · rw [← hhalf]
    exact hm ⟨ha, by linarith⟩ hc ha'
  · rw [← hhalf]
    exact hm hc ⟨by linarith, hb'⟩ hb
