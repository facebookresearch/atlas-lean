/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianOpposedShiftCalibration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory

example (h a b : ℝ) (hn : h ≠ 0) (f : ℝ → ℝ) (lp : MemLp f 2 (gaussianReal 0 1))
    (m : (∫ x,f x ∂gaussianReal 0 1)=0) (plus : (∫ x,f x ∂gaussianReal h 1)=a+b)
    (minus : (∫ x,f x ∂gaussianReal (-h) 1)=a-b) :
    a^2/((exp (h^2)+exp (-(h^2)))/2-1)+b^2/((exp (h^2)-exp (-(h^2)))/2) ≤
      ∫ x,f x^2 ∂gaussianReal 0 1 := by
  have e := (gaussian_opposed_shift_calibration h a b hn).2.2 f ⟨lp,m,plus,minus⟩
  rw [e]; exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
