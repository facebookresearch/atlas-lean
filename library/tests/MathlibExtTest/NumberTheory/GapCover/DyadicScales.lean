/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.DyadicScales
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example : level 3 (2 : Fin 4) = 12 := by norm_num [level]
example : levelWeight (2 : Fin 4) = 1 / 4 := by norm_num [levelWeight]

-- The two cutoffs on an empty family allow base mass one half and upper factor two.
private def r : Empty → ℕ := Empty.elim

private lemma bounds : LevelBounds r 2 1 (1 / 2) 2 where
  pos := by norm_num
  base := by norm_num
  const := by norm_num
  count := by decide
  lower u := by fin_cases u <;> norm_num [scaleSum]
  upper u := by fin_cases u <;> norm_num [scaleSum]
  moment u := by fin_cases u <;> norm_num [scaleSum, level]

example : 1 ≤ ∑ t, scaleWeight r (level 1 : Fin 2 → ℝ) levelWeight true t := by
  have h := missing_mass bounds
  norm_num at h
  exact h
