/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# `Γ(1 + i x) Γ(1 - i x) = π x / sinh (π x)`

For real `x > 0`, `Γ(1 + i x) Γ(1 - i x) = π x / sinh (π x)` (from Euler's reflection formula and the
functional equation; equivalently `|Γ(1 + i x)|² = π x / sinh (π x)`).

## Main declarations

* `Complex.Gamma_one_add_mul_I_mul_Gamma_one_sub_mul_I`
-/

@[expose] public section

open Complex

namespace Complex

/-- For `x > 0`, `Γ(1 + x i) Γ(1 - x i) = π x / sinh (π x)`. -/
theorem Gamma_one_add_mul_I_mul_Gamma_one_sub_mul_I (x : ℝ) (hx : 0 < x) :
    Gamma (1 + ↑x * I) * Gamma (1 - ↑x * I) =
      ↑(Real.pi * x / Real.sinh (Real.pi * x)) := by
  have hxI : (↑x : ℂ) * I ≠ 0 := by
    apply mul_ne_zero
    · exact ofReal_ne_zero.mpr (ne_of_gt hx)
    · exact I_ne_zero
  have h1 := Complex.Gamma_mul_Gamma_one_sub (↑x * I)
  have h2 : Gamma (1 + ↑x * I) = ↑x * I * Gamma (↑x * I) := by
    have h := Complex.Gamma_add_one (↑x * I) hxI
    rw [add_comm] at h; exact h
  have h4 : sin (↑Real.pi * (↑x * I)) = Complex.sinh (↑Real.pi * ↑x) * I := by
    have : (↑Real.pi : ℂ) * (↑x * I) = (↑Real.pi * ↑x) * I := by ring
    rw [this, Complex.sin_mul_I]
  have h5 : Complex.sinh (↑Real.pi * (↑x : ℂ)) = ↑(Real.sinh (Real.pi * x)) := by
    rw [← ofReal_mul, ← Complex.ofReal_sinh]
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx))
  rw [h4, h5] at h1
  have hsinh' : (↑(Real.sinh (Real.pi * x)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsinh
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have key : Gamma (1 + ↑x * I) * Gamma (1 - ↑x * I) =
      ↑x * I * (↑Real.pi / (↑(Real.sinh (Real.pi * x)) * I)) := by
    calc Gamma (1 + ↑x * I) * Gamma (1 - ↑x * I)
        = ↑x * I * (Gamma (↑x * I) * Gamma (1 - ↑x * I)) := by rw [h2]; ring
      _ = ↑x * I * (↑Real.pi / (↑(Real.sinh (Real.pi * x)) * I)) := by rw [h1]
  rw [key]
  have : ↑x * I * (↑Real.pi / (↑(Real.sinh (Real.pi * x)) * I)) =
      ↑x * ↑Real.pi / ↑(Real.sinh (Real.pi * x)) := by
    field_simp
  rw [this]
  push_cast
  ring

end Complex
