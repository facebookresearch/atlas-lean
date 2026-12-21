/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoDurationBackupTiming
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- Durations 1 and 4, short mass 4/5, uniform backup up to 4 and fee 1/2:
-- every other nonnegative launch time is strictly worse than time one.
example : let gain := fun d : ℝ => (∫ x in (0:ℝ)..4,max 0 (d-x))/4
    let G := fun t : ℝ => (if t<1 then (4/5)*(gain (1-t)-1/2) else 0)+
      (if t<4 then (1-4/5)*(gain (4-t)-1/2) else 0)
    ∀ t≥0,t≠1 → G t<G 1 := by
  intro gain G
  exact (two_duration_backup_timing 1 4 4 (4/5) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by constructor <;> norm_num)).2.2.2.mpr (by constructor <;> norm_num)
