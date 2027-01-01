/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.Acoustics.RectangularDuct

/-!
# Three regimes in one square duct

With both widths `π` and unit speed and frequency, the first three transverse indices
exhibit propagation, cut-off and decay.

## i. Overview

Use the existence result for the outgoing root in each case. At cut-off also check the
normal derivative on the far wall for an imaginary amplitude.

## ii. Key results

Examples only.

## iii. Table of contents

* A. Plane, threshold and evanescent modes

## iv. References

* `PhyslibExt.ClassicalMechanics.Acoustics.RectangularDuct`
-/

open Acoustics Complex Real Set

/-! ## A. Plane, threshold and evanescent modes -/

example : ∃ k : ℂ, (1 : ℂ) = k ^ 2 ∧ k.im = 0 ∧ 0 < k.re := by
  obtain ⟨⟨k, hk, hr, hi⟩, modes⟩ := rectangular_duct_modes pi_pos pi_pos one_pos one_pos
    0 0 one_ne_zero
  obtain ⟨-, -, -, -, branches⟩ := modes k hk
  obtain ⟨him, hre, -⟩ := (branches hr hi).2.2.2 rfl rfl
  exact ⟨k, by simpa using hk, him, hre⟩

example : HasDerivAt (fun y : ℝ => I * Complex.cos y) 0 π := by
  obtain ⟨⟨k, hk, hr, hi⟩, modes⟩ := rectangular_duct_modes pi_pos pi_pos one_pos one_pos
    1 0 I_ne_zero
  obtain ⟨-, -, wall, -, branches⟩ := modes k hk
  have hk₀ := (branches hr hi).2.2.1 (by simp [pi_pos.ne'])
  simpa [hk₀, pi_pos.ne'] using (wall 1 one_pos 0 (left_mem_Icc.mpr pi_pos.le)).2

example : ∃ k : ℂ, ∀ x > (0 : ℝ), Complex.exp (I * k * x) = (Real.exp (-√3 * x) : ℂ) := by
  obtain ⟨⟨k, hk, hr, hi⟩, modes⟩ := rectangular_duct_modes pi_pos pi_pos one_pos one_pos
    2 0 one_ne_zero
  obtain ⟨-, -, -, -, branches⟩ := modes k hk
  have hp : (2 : ℝ) * π / π = 2 := mul_div_cancel_right₀ _ pi_pos.ne'
  have hcut : 1 * √(((2 : ℕ) * π / π) ^ 2 + ((0 : ℕ) * π / π) ^ 2) = 2 := by
    rw [Nat.cast_ofNat, hp, Nat.cast_zero, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0),
      add_zero, Real.sqrt_sq (by norm_num), one_mul]
  have he := ((branches hr hi).2.1 (by rw [hcut]; norm_num)).2
  refine ⟨k, ?_⟩
  rw [hcut] at he
  norm_num at he ⊢
  exact he
