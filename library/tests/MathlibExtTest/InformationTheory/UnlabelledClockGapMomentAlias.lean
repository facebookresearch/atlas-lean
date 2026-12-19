/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnlabelledClockGapMomentAlias
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- The same mean and second moment admit two genuinely different total scales.
example : let fits := fun s : ℝ => ∃ u v : ℝ, 0<u ∧ 0<v ∧ u+v=s ∧
      (u*(∫ x : ℝ in Ioi 0,exp (-x)*(u*x)^1)+v*(∫ x : ℝ in Ioi 0,exp (-x)*(v*x)^1))/(u+v)=1 ∧
      (u*(∫ x : ℝ in Ioi 0,exp (-x)*(u*x)^2)+v*(∫ x : ℝ in Ioi 0,exp (-x)*(v*x)^2))/(u+v)=
        2*(10/9)
    fits (4/3) ∧ fits (5/3) := by
  intro fits
  have e (s : ℝ) := (unlabelled_clock_gap_moment_alias 1 (10/9) s (by norm_num)).1
  exact ⟨(e _).mpr (by norm_num), (e _).mpr (by norm_num)⟩
