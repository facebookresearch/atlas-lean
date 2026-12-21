/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.DecadicAbsorbance
import Mathlib.Tactic.NormNum

/-!
# Regression checks for decadic absorbance

An absorptance of `0.9` transmits a tenth of the light: absorbance one.
-/

open WantedExt.Chemistry.DecadicAbsorbanceWanted

-- Absorptance 0.9 leaves internal transmittance 0.1, so the decadic absorbance is 1.
example : (decadic_absorbance 0.9 (by norm_num) (by norm_num)).1 = 1 := by
  have h := (decadic_absorbance 0.9 (by norm_num) (by norm_num)).2.1
  rw [h, show (1 : ℝ) - 0.9 = 10⁻¹ by norm_num, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

-- Power readings 50 and 5 with absorptance 0.9 balance and give the same absorbance.
example :
    (decadic_absorbance 0.9 (by norm_num) (by norm_num)).1 = Real.logb 10 (50 / 5) :=
  ((decadic_absorbance 0.9 (by norm_num) (by norm_num)).2.2.2 50 5 (by norm_num) (by norm_num)
    (by norm_num)).2.2.1
