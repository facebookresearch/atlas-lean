/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.WeightGain
import Mathlib.Tactic

open Finset Real Filter MathlibExt.NumberTheory.GapCover
open Nat.SquareInterval (density density_pos)

-- Fix a requested gain before choosing either cutoff.
example : ∃ m k : ℕ, 0 < k ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ R : ℕ in atTop,
    ∃ (U : (Fin k → Fin m) → gapPrimes w R → Finset (Fin k)) (M : ℝ),
      GainData w R k (scaleCoeff levelWeight) U 100 M ∧ 100 * log R * density w ≤ k * M := by
  obtain ⟨m, k, _, hk, hw⟩ := weight_gain (by norm_num : (0 : ℝ) < 100)
  refine ⟨m, k, hk, ?_⟩
  filter_upwards [hw] with w hw'
  filter_upwards [hw'] with R hr
  obtain ⟨U, M, H⟩ := hr.2
  refine ⟨U, M, H, le_trans ?_ H.gain⟩
  have hp := density_pos w
  have hl := log_natCast_nonneg R
  exact le_mul_of_one_le_right (by positivity) H.ordinary
