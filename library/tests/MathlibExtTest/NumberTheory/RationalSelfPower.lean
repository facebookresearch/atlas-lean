/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalSelfPower
import Mathlib.NumberTheory.Real.Irrational

-- A nonintegral rational whose numerator and denominator are both squares.
example : Irrational ((4 / 9 : ℝ) ^ (4 / 9 : ℝ)) := by
  rintro ⟨q, hq⟩
  have h := (Rat.rpow_self_mem_rat_iff (x := 4 / 9) (by decide +kernel)).mp ⟨q, by simpa using hq.symm⟩
  exact (by decide +kernel : (4 / 9 : ℚ).den ≠ 1) h
