/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SingularModulusDegree
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the degree of a singular modulus

We compute the degrees for discriminants −31 and −80, allowing a negative leading
coefficient in the first case and a nonfundamental discriminant in the second.
-/

open scoped UpperHalfPlane
open MathlibExt.NumberTheory.SingularModulus Complex

namespace MathlibExtTest.NumberTheory.SingularModulusDegree

private noncomputable def z31 : ℍ :=
  ⟨(-1 + I * Real.sqrt 31) / 4, by simp⟩

example : Module.finrank ℚ (IntermediateField.adjoin ℚ {WLight.jFunction z31}) = 3 := by
  have h : ((Real.sqrt 31 : ℝ) : ℂ) ^ 2 = 31 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
  refine (finrank_adjoin_jFunction_eq_gaussClassNumber z31 (-2) (-1) (-4)
    (by decide) ?_).trans (by decide +kernel)
  norm_num only [z31, UpperHalfPlane.coe_mk, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
  linear_combination -(I ^ 2 * h + 31 * I_sq) / 8

private noncomputable def z80 : ℍ :=
  ⟨I * Real.sqrt 5 / 2, by simp⟩

example : Module.finrank ℚ (IntermediateField.adjoin ℚ {WLight.jFunction z80}) = 4 := by
  have h : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  refine (finrank_adjoin_jFunction_eq_gaussClassNumber z80 4 0 5
    (by decide) ?_).trans (by decide +kernel)
  norm_num only [z80, UpperHalfPlane.coe_mk, Int.cast_zero, Int.cast_ofNat]
  linear_combination I ^ 2 * h + 5 * I_sq

end MathlibExtTest.NumberTheory.SingularModulusDegree
