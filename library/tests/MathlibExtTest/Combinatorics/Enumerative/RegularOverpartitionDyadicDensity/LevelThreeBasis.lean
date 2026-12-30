/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelThreeBasis

open MetaMathlibExt.RegularOverpartitionDyadicDensity PowerSeries

example : coeff 6 levelThreeSeries = 1 := by
  rw [levelThreeSeries_even 3, levelThreeSeries, coeff_mk]
  decide

example : coeff 5 levelThreeSeries = 0 := by
  simpa [coeff_heckeModTwo] using
    congrArg (coeff 1) (heckeModTwo_levelThreeSeries (p := 5) (by decide) (by decide))

example : ∃ a : PowerSeries ℤ, coeff 0 a = 0 ∧ coeff 1 a = 0 ∧ Odd (coeff 2 a) ∧
    PowerSeries.map (Int.castRingHom (ZMod 2)) a = levelThreeSeries ^ 2 := by
  obtain ⟨_, a, _, h, h₂, hr⟩ := levelThree_column 1 2 (by decide)
  exact ⟨a, h 0 (by decide), h 1 (by decide), h₂, hr⟩
