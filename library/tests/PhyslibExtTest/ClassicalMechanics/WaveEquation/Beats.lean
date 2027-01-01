/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.WaveEquation.Beats
import Mathlib.Tactic.NormNum

/-!
# Tests for the beats of two harmonic waves

Instances of `beats_of_two_harmonic_waves` with concrete frequencies and amplitudes.
-/

open Real PhyslibExt.ClassicalMechanics.WaveEquation.Beats

-- Frequencies `3` and `1` give a squared envelope of period `π` at the origin.
example :
    Function.Periodic (fun t => 2 * (1 : ℝ) ^ 2 * (1 + cos ((3 - 1) * t - (0 - 0) * 0))) π := by
  have h := ((beats_of_two_harmonic_waves 1 3 1 0 0).2.2.1 (by norm_num) 0).1
  norm_num at h ⊢
  simpa using h

-- Amplitudes `2` and `1` in phase give intensity `9`, and in antiphase intensity `1`.
example : (2 : ℝ) ^ 2 + 1 ^ 2 + 2 * 2 * 1 * cos (0 - 0) = (2 + 1) ^ 2 ∧
    (2 : ℝ) ^ 2 + 1 ^ 2 + 2 * 2 * 1 * cos (π - 0) = (2 - 1) ^ 2 := by
  have h₀ := ((beats_of_two_harmonic_waves 0 0 0 0 0).2.2.2.2.1 2 1 0 0 (by norm_num)
    (by norm_num)).2.2.2.1 rfl
  have hπ := ((beats_of_two_harmonic_waves 0 0 0 0 0).2.2.2.2.1 2 1 π 0 (by norm_num)
    (by norm_num)).2.2.2.2 (by ring)
  exact ⟨h₀, hπ⟩
