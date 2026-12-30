/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.FaradayResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the first subharmonic response

A standing wave can have a stationary node while the whole pattern has period `2π`.

## i. Overview

Compare the drive `cos (2t)` with a two-point field of elevations `0` and `cos t`.

## ii. Key results

The field qualifies, but a field repeating after one drive cycle does not.

## iii. Table of contents

* A. Common periods

## iv. References

* `PhyslibExt.EarthScience.FaradayResponse`

## A. Common periods
-/

open FaradayResponse Real

/-- The oscillating point determines the period even though the other point is stationary. -/
example : first (fun t => cos (2 * t)) (fun x : Bool => fun t => if x then cos t else 0) π := by
  have bound (s : ℝ) (hs : 0 < s) (hc : cos s = 1) : 2 * π ≤ s := by
    apply le_of_not_gt
    intro hlt
    exact hs.ne' ((cos_eq_one_iff_of_lt_of_lt ((neg_lt_zero.mpr two_pi_pos).trans hs) hlt).mp hc)
  apply (rules _ _ _).1.mpr
  refine ⟨⟨⟨pi_pos, ?_⟩, ?_⟩, ⟨true, 0, π, ?_⟩, two_pi_pos, ?_, ?_⟩
  · intro t
    simp only [mul_add, cos_add_two_pi]
  · rintro s ⟨hs, hper⟩
    apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : ℝ) < 2)).mp
    exact bound _ (mul_pos zero_lt_two hs) (by simpa using hper 0)
  · norm_num [cos_pi, cos_zero]
  · intro x t
    simp only [cos_add_two_pi]
  · intro s hs hper
    exact bound s hs (by simpa using hper true 0)

/-- A shift of `T` that already preserves the field rules out first subharmonic response. -/
example {X : Type*} (drive : ℝ → ℝ) (η : X → ℝ → ℝ) (T : ℝ)
    (h : ∀ x, Function.Periodic (η x) T) : ¬ first drive η T := by
  intro hf
  obtain ⟨x, t, hne⟩ := ((rules drive η T).2 hf).2.2.1
  exact hne (h x t)

/-- Spatial variation without time variation does not suffice. -/
example {X : Type*} (drive : ℝ → ℝ) (a : X → ℝ) (T : ℝ) :
    ¬ first drive (fun x _ => a x) T := by
  rintro ⟨_, ⟨x, u, v, h⟩, _⟩
  exact h rfl
