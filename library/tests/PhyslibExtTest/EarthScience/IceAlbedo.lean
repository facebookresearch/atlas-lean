/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.IceAlbedo
import Mathlib.Tactic.NormNum

/-! # Tests for the piecewise-linear ice-albedo profile -/

open EarthScience IceAlbedo Set

-- Both extreme albedos are allowed. The two plateaus include the joining temperatures.
example : profile 0 2 1 0 (-1) = 1 ∧ profile 0 2 1 0 0 = 1 ∧
    profile 0 2 1 0 2 = 0 ∧ profile 0 2 1 0 3 = 0 := by
  norm_num [profile, IceAlbedo.slope, min_def, max_def]

-- The interior derivative is the negative of the Lipschitz constant.
example : LipschitzWith (1 / 2 : ℝ).toNNReal (profile 0 2 1 0) ∧
    HasDerivAt (profile 0 2 1 0) (-(1 / 2)) 1 := by
  obtain ⟨_, _, _, hl, _, _, _, _, _, hd⟩ := rules (i := 0) (f := 2) (a := 1) (b := 0)
    (by norm_num) le_rfl zero_lt_one le_rfl
  constructor
  · simpa [IceAlbedo.slope] using hl
  · simpa [IceAlbedo.slope] using hd 1 (by norm_num)

-- The affine benchmark holds at both ends of the closed transition interval.
example : profile (-10) 10 0.6 0.3 (-10) = 0.6 ∧ profile (-10) 10 0.6 0.3 10 = 0.3 := by
  rw [benchmark.2 (-10) (by norm_num), benchmark.2 10 (by norm_num)]
  norm_num

-- At zero degrees, the model absorbs 55 percent of its mean solar input.
example : ∃ m : BudykoSellersModel, m.albedo = profile (-10) 10 0.6 0.3 ∧ m.netFlux 0 = 1.2 := by
  obtain ⟨m, hm, _, hS, hA, hB⟩ := exists_model (i := -10) (f := 10) (a := 0.6) (b := 0.3)
    (C := 2) (S := 16) (A := 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one
  refine ⟨m, hm, ?_⟩
  rw [BudykoSellersModel.netFlux, BudykoSellersModel.meanSolarInput, hS, hm,
    benchmark.2 0 (by norm_num), hA, hB]
  norm_num
