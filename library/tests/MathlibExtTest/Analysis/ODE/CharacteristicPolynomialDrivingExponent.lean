/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.CharacteristicPolynomialDrivingExponent

/-! Tests for `MathlibExt.Analysis.ODE.DrivingExponent`.

* For `x'' + x = g` (constants `c₀ = 1`, `c₁ = 0`), `P(z) = z² + 1`, the multiplicity is `1` at `i`
  and at `-i`, and `0` at `0`.
* For `x'' - 2x' + x = g` (constants `c₀ = 1`, `c₁ = -2`), `P(z) = (z - 1)²`, a double root: the
  multiplicity at `1` is `2`.
* For `x'' + x`, the left side applied to the constant function `5` is `5`. -/

open Polynomial Complex MathlibExt.Analysis.ODE.DrivingExponent

namespace MathlibExtTest.Analysis.ODE.CharacteristicPolynomialDrivingExponent

-- `x'' + x`: the characteristic polynomial is `z² + 1`.
example : charPolynomial (![1, 0] : Fin 2 → ℂ) = X ^ 2 + 1 := by
  simp [charPolynomial, Fin.sum_univ_two]

-- `x'' + x`: the multiplicity at `i` and at `-i` is `1`.
example : drivingMultiplicity (![1, 0] : Fin 2 → ℂ) I = 1 := by
  refine ((exists_eq_pow_mul_iff_eq_drivingMultiplicity _ _ 1).1 ⟨X + C I, ?_, ?_⟩).symm
  · simp only [charPolynomial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_one, map_zero,
      mul_one, zero_mul, add_zero]
    have hI : (C I : ℂ[X]) * C I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
    linear_combination hI
  · simp

example : drivingMultiplicity (![1, 0] : Fin 2 → ℂ) (-I) = 1 := by
  refine ((exists_eq_pow_mul_iff_eq_drivingMultiplicity _ _ 1).1 ⟨X - C I, ?_, ?_⟩).symm
  · simp only [charPolynomial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_one, map_zero,
      mul_one, zero_mul, add_zero, map_neg, sub_neg_eq_add]
    have hI : (C I : ℂ[X]) * C I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
    linear_combination hI
  · rw [eval_sub, eval_X, eval_C]
    intro h
    have h2 : (2 : ℂ) * I = 0 := by linear_combination -h
    simp [I_ne_zero] at h2

-- `x'' + x`: the multiplicity at `0` is `0`, since `P(0) = 1 ≠ 0`.
example : drivingMultiplicity (![1, 0] : Fin 2 → ℂ) 0 = 0 := by
  rw [drivingMultiplicity_eq_zero_iff]
  simp [charPolynomial, Fin.sum_univ_two]

-- `x'' - 2x' + x`: a double root at `1`.
example : drivingMultiplicity (![1, -2] : Fin 2 → ℂ) 1 = 2 := by
  refine ((exists_eq_pow_mul_iff_eq_drivingMultiplicity _ _ 2).1 ⟨1, ?_, by simp⟩).symm
  simp only [charPolynomial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_one, map_neg,
    mul_one, map_ofNat]
  ring

-- `x'' + x` applied to the constant function `5`.
example (t : ℝ) : charOperator (![1, 0] : Fin 2 → ℂ) (fun _ => 5) t = 5 := by
  simp [charOperator, iteratedDeriv_const]

end MathlibExtTest.Analysis.ODE.CharacteristicPolynomialDrivingExponent
