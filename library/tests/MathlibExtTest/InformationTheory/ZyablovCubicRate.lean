/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ZyablovCubicRate

open InformationTheory.Zyablov Real

-- Gap 1/8: positive slack 1/32 leaves outer rate 1/13. Check the actual entropy
-- expression, including the logarithm base and the product of the two rates.
example : 1 / 2048 ≤ (1 - binEntropy (7 / 16) / log 2) / 13 := by
  obtain ⟨_, _, _, h⟩ := cubic_witness (γ := 1 / 8) (s := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [rateAt, innerRate, div_eq_mul_inv] at h ⊢
  linarith

-- Here the target distance is zero, so the product reduces to the inner rate.
example : 1 / 32 ≤ innerRate (1 / 4) := by
  obtain ⟨_, _, _, h⟩ := cubic_witness (γ := 1 / 2) (s := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [rateAt] at h
  exact h

-- Slack equal to the gap leaves no admissible inner distance: a fixed positive slack cannot
-- simply be retained while the gap tends to zero.
example {γ : ℝ} : Set.Ioo (1 / 2 - γ + γ) (1 / 2) = ∅ := by simp
