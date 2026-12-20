/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactlyOneDivisorDensity
import Mathlib.Tactic.NormNum

open Finset MathlibExt.NumberTheory.ExactlyOneDivisorDensity
open MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted

private theorem density_of_count (m L k : ℕ) (hL : 0 < L) (hperiod : ∀ d ∈ Ioo 1 m, d ∣ L)
    (hcount : ((range L).filter (fun x ↦ ((Ioo 1 m).filter (· ∣ x)).card = 1)).card = k) :
    deltaOne 1 m = (k : ℝ) / L := by
  rw [deltaOne_eq_residue_count_div 1 m L hL hperiod, hcount]

-- At the first prime step there are three qualifying residues in each period of six.
example : deltaOne 1 4 = deltaOne 1 3 := by
  rw [density_of_count 4 6 3 (by decide) (by decide) (by decide),
    density_of_count 3 2 1 (by decide) (by decide) (by decide)]
  norm_num

-- Adding 4 leaves just the residues 2, 3, 9, and 10 out of each period of twelve.
example : deltaOne 1 5 < deltaOne 1 4 := by
  rw [density_of_count 5 12 4 (by decide) (by decide) (by decide),
    density_of_count 4 6 3 (by decide) (by decide) (by decide)]
  norm_num

-- At the next small-prime step, adding 5 leaves the density unchanged.
example : deltaOne 1 6 = deltaOne 1 5 := by
  rw [density_of_count 6 60 20 (by decide) (by decide) (by decide),
    density_of_count 5 12 4 (by decide) (by decide) (by decide)]
  norm_num

-- On adding 7, the seven blocks' old count is 140; four more residues are lost than gained.
set_option maxRecDepth 2048 in
example : deltaOne 1 8 < deltaOne 1 7 := by
  rw [density_of_count 8 420 136 (by decide) (by decide) (by decide),
    density_of_count 7 60 20 (by decide) (by decide) (by decide)]
  norm_num

-- The residues 0, 2, 3, and 4 include one double hit at 0, so the natural density is one half.
example : (exactlyOneDivisorIn 1 4).HasDensity (1 / 2) := by
  have h := hasDensity_exactlyOneDivisorIn 1 4
  rw [density_of_count 4 6 3 (by decide) (by decide) (by decide)] at h
  norm_num at h ⊢
  exact h

example : exactlyOneDivisorDensityAntitoneAtOne := exactlyOneDivisorDensityAntitoneAtOne_holds

-- In a common period of 420 the three counts are 147, 140, and 152, respectively.
set_option maxRecDepth 2048 in
example : deltaOne 3 7 < deltaOne 3 6 ∧ deltaOne 3 7 < deltaOne 3 8 := by
  rw [deltaOne_eq_residue_count_div 3 6 420 (by decide) (by decide),
    deltaOne_eq_residue_count_div 3 7 420 (by decide) (by decide),
    deltaOne_eq_residue_count_div 3 8 420 (by decide) (by decide)]
  have hperiod : (0 : ℝ) < (↑(420 : ℕ) : ℝ) := by norm_num
  constructor <;> rw [div_lt_div_iff_of_pos_right hperiod, Nat.cast_lt] <;> decide

example : ¬ exactlyOneDivisorDensityUnimodal := exactlyOneDivisorDensityUnimodal_refuted
