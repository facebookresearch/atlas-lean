/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.BiquadraticThreeSeven
import Mathlib.Analysis.Real.Sqrt

open MathlibExt.NumberTheory

example : (Real.sqrt 3 + Real.sqrt 7) / 2 ∉
    Algebra.adjoin ℤ ({Real.sqrt 3, Real.sqrt 7} : Set ℝ) :=
  (biquadratic_three_seven_missing_integer (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7))).2

#print axioms biquadratic_three_seven_missing_integer
