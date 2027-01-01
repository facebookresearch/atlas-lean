/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubledExtremeOverlapCalibration
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- In the stated integral model, four-by-four panels with readings 1/25 and 9/100 have
-- one shared slot before doubling and a single effective scale of nine.
example (c : ℕ) (cp : 0 < c) (ca : 2*c ≤ 4) (g : ℝ) :
    let I := fun j : ℕ => ∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..y,x^(4:ℕ)*y^(4-j)
    let V := fun j => I j+I j-1/(5*5)
    (0<g ∧ g*V c=1/25 ∧ g*V (2*c)=9/100) ↔ (c:ℝ)=1 ∧ g=9 := by
  intro I V
  have z := doubled_extreme_overlap_calibration 4 4 (1/25) (9/100) (by norm_num) c cp
    (by simpa using ca) g
  convert z using 1 <;> norm_num [V,I]
