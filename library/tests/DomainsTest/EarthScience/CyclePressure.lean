/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.CyclePressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open CyclePressure Real Set

-- In this hypothetical series, the ratio reaches one at an unobserved count.
private noncomputable def rise (t : ℝ) : ℝ := if t < 1 then 100 * t else 100

example : measured rise 1 = 1 ∧ threshold {3 / 4, 3 / 2, 2} rise (3 / 2) := by
  refine ⟨by norm_num [measured, rise], by norm_num, ⟨by simp, by norm_num [measured, rise]⟩, ?_⟩
  rintro t ⟨ht, he⟩
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · norm_num [measured, rise] at he
  · exact le_rfl
  · norm_num

-- At the first observation the measured ratio is 3/4, while the model gives 1/3.
example : measured rise (3 / 4) = 3 / 4 ∧
    model (3 / 2) (1 / 2) (by norm_num) (by norm_num) ⟨3 / 4, by norm_num⟩ = 1 / 3 := by
  refine ⟨by norm_num [measured, rise], ?_⟩
  have ha : arcsin (1 / 2) = π / 6 :=
    arcsin_eq_of_sin_eq sin_pi_div_six (by constructor <;> linarith [pi_pos])
  norm_num [model, Real.rpow_one, ha, div_mul_div_cancel₀ pi_ne_zero]

-- For any observation series with this threshold, the model has the stated range and endpoints.
example (times : Set ℝ) (u : ℝ → ℝ) (h : threshold times u (3 / 2)) :
    model (3 / 2) 1 h.1 zero_lt_one ⟨3 / 4, by norm_num⟩ ∈ Icc (0 : ℝ) 1 ∧
    model (3 / 2) 1 h.1 zero_lt_one ⟨0, by norm_num⟩ = 0 ∧
    model (3 / 2) 1 h.1 zero_lt_one ⟨3 / 2, by norm_num⟩ = 1 := by
  obtain ⟨_, _, _, _, _, hr, h0, hL⟩ := rules times u (3 / 2) 1 h zero_lt_one
  exact ⟨hr _, h0, hL⟩
