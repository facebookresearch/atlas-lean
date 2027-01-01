/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroupComplexTrace

namespace MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroupComplexTrace

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

local notation "SL₂ℂ" => _root_.Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "M₂ℂ" => _root_.Matrix (Fin 2) (Fin 2) ℂ

-- The unipotent matrices `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]` of determinant one.
private def upper : SL₂ℂ := ⟨!![1, 1; 0, 1], by simp [_root_.Matrix.det_fin_two]⟩

private def lower : SL₂ℂ := ⟨!![1, 0; 1, 1], by simp [_root_.Matrix.det_fin_two]⟩

private theorem coe_upper : (upper : M₂ℂ) = !![1, 1; 0, 1] := rfl

private theorem coe_lower : (lower : M₂ℂ) = !![1, 0; 1, 1] := rfl

-- Both traces are `2`, `upper * lower = !![2, 1; 1, 1]` has trace `3` and
-- `upper * lower⁻¹ = !![0, 1; -1, 1]` has trace `1`: the identity reads `2 * 2 = 3 + 1`.
example : (upper : M₂ℂ).trace = 2 ∧ (lower : M₂ℂ).trace = 2 := by
  rw [coe_upper, coe_lower, trace_fin_two_of, trace_fin_two_of]
  norm_num

example : ((upper * lower : SL₂ℂ) : M₂ℂ).trace = 3 := by
  rw [coe_mul, coe_upper, coe_lower, mul_fin_two, trace_fin_two_of]
  norm_num

example : ((upper * lower⁻¹ : SL₂ℂ) : M₂ℂ).trace = 1 := by
  rw [coe_mul, coe_inv, coe_upper, coe_lower, adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
  norm_num

example :
    (upper : M₂ℂ).trace * (lower : M₂ℂ).trace =
      ((upper * lower : SL₂ℂ) : M₂ℂ).trace + ((upper * lower⁻¹ : SL₂ℂ) : M₂ℂ).trace :=
  trace_mul_trace_eq_trace_mul_add_trace_mul_inv upper lower

-- With `A = 1`: inversion preserves the trace.
example (B : SL₂ℂ) : ((B⁻¹ : SL₂ℂ) : M₂ℂ).trace = (B : M₂ℂ).trace := by
  have h := trace_mul_trace_eq_trace_mul_add_trace_mul_inv 1 B
  simp only [one_mul, coe_one, trace_one, Fintype.card_fin] at h
  push_cast at h
  linear_combination -h

-- With `B = A`: the trace of the square is `(tr A)² - 2`.
example (A : SL₂ℂ) : ((A * A : SL₂ℂ) : M₂ℂ).trace = (A : M₂ℂ).trace ^ 2 - 2 := by
  have h := trace_mul_trace_eq_trace_mul_add_trace_mul_inv A A
  simp only [mul_inv_cancel, coe_one, trace_one, Fintype.card_fin] at h
  push_cast at h
  linear_combination -h

end MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroupComplexTrace
