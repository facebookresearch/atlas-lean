/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourFenceTriangularCalibration
import Mathlib.Tactic

open InformationTheory

-- Four voltages from the support [-2,6] exclude every rival fit with a positive coefficient.
example (A l r B : ℝ) (a : 0 < A)
    (read : (![B+A*(l-1)^2,B+A*(l+1)^2,B+A*(l+r+4)^2/2-A*(r+1)^2,
      B+A*(l+r+4)^2/2-A*(r-1)^2] : Fin 4 → ℝ) = ![1,9,23,31]) : A=1 ∧ l=2 ∧ r=2 ∧ B=0 := by
  have h := (four_fence_triangular_calibration 4 (by norm_num)).1 A l r B 1 2 2 0
    a (by norm_num)
  apply h.mp; convert read using 1; funext i; fin_cases i <;> norm_num
