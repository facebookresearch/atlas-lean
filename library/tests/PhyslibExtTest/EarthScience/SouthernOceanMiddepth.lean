/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.SouthernOceanMiddepth
import Mathlib.Tactic.NormNum

/-!
# Middepth balance with and without eddy return

At fixed wind forcing, a nonzero eddy diffusivity halves the depth in this example.

## i. Overview

Set the basin span to 6, the channel width to 3, the density to 2, the wind stress to 8
and the buoyancy range to 2. The two Coriolis magnitudes are 3 and 4. The Ekman inflow
is 8 and northern formation at depth `h` is `h²/2`.

## ii. Key results

With no eddy return the unique positive depth is 4. For `K = 3/2` it is 2, with an
eddy return of 6 and a remaining transport of 2. The other algebraic root is negative.

## iii. Table of contents

- A. Wind forcing alone
- B. Compensating eddies

## iv. References

- `PhyslibExt.EarthScience.SouthernOceanMiddepth`
-/

open Real PhyslibExt.EarthScience.SouthernOceanMiddepth

/-! ## A. Wind forcing alone -/

private lemma wind_depth : √(16 : ℝ) = 4 :=
  (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

example (h : ℝ) :
    (0 < h ∧ (8 / (2 * 3) - 0 * (h / 3)) * 6 = 2 * h ^ 2 / 4) ↔ h = 4 := by
  have he := eddy_compensated_depth_iff (h := h) (Lx := 6) (ls := 3) (ρ := 2) (τ := 8)
    (K := 0) (f₁ := 3) (f₃ := 4) (Δb := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  norm_num [wind_depth, sqrt_one] at he ⊢
  exact he

/-! ## B. Compensating eddies -/

example (h : ℝ) :
    (0 < h ∧ (8 / (2 * 3) - 3 / 2 * (h / 3)) * 6 = 2 * h ^ 2 / 4) ↔ h = 2 := by
  have hs : √(9 : ℝ) = 3 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : √(25 / 16 : ℝ) = 5 / 4 :=
    (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have he := eddy_compensated_depth_iff (h := h) (Lx := 6) (ls := 3) (ρ := 2) (τ := 8)
    (K := 3 / 2) (f₁ := 3) (f₃ := 4) (Δb := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
  norm_num [wind_depth, hs, ht] at he ⊢
  exact he
