/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.LogModulusFibre

open MultivariateLaurent

private def point : Fin 2 → {z : ℂ // z ≠ 0} :=
  ![⟨1, one_ne_zero⟩, ⟨2 * Complex.I, mul_ne_zero (by norm_num) Complex.I_ne_zero⟩]

example : logModulus point = ![0, Real.log 2] := by
  ext i
  fin_cases i <;> norm_num [logModulus, point, norm_mul]

example : point ∈ logModulusFibre ![0, Real.log 2] := by
  change logModulus point = ![0, Real.log 2]
  ext i
  fin_cases i <;> norm_num [logModulus, point, norm_mul]

example : point ∉ logModulusFibre ![Real.log 2, 0] := by
  intro h
  have h0 := mem_logModulusFibre_iff.mp h 0
  have hlog : Real.exp (Real.log 2) = (2 : ℝ) := Real.exp_log (by norm_num)
  norm_num [point, hlog] at h0
