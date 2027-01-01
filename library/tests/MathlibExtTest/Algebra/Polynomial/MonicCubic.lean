/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.MonicCubic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The family `X³ − 3X + c`

The sign changes at `c = ±2`. At the upper endpoint two roots coincide but the vertices
above those two roots are still distinct.
-/

open Polynomial

private theorem radius_one : Real.sqrt (0 ^ 2 - 3 * (-3)) / 3 = 1 := by
  rw [show (0 : ℝ) ^ 2 - 3 * (-3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example (c : ℝ) :
    let Δ := (⟨1, 0, -3, c⟩ : Cubic ℝ).discr
    (0 < Δ ↔ -2 < c ∧ c < 2) ∧ (Δ = 0 ↔ c = -2 ∨ c = 2) ∧ (Δ < 0 ↔ c < -2 ∨ 2 < c) := by
  have h := (Cubic.discr_monic_sign_iff 0 (-3) c (by norm_num)).2
  rw [radius_one] at h
  norm_num at h
  exact h

example : dist (⟨1, 3 / Real.sqrt 3⟩ : ℂ) ⟨1, -3 / Real.sqrt 3⟩ = 2 * Real.sqrt 3 := by
  have h : (Cubic.map Complex.ofRealHom ⟨1, 0, -3, 2⟩).roots = {1, 1, -2} := by
    have he : (Cubic.map Complex.ofRealHom ⟨1, 0, -3, 2⟩).toPoly =
        (X - C 1) * (X - C 1) * (X - C (-2)) := by
      simp [Cubic.toPoly, Cubic.map, map_ofNat]
      ring
    rw [Cubic.roots, he, roots_mul (mul_ne_zero (mul_ne_zero
      (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    simp
  have he := Cubic.equilateral_triangle_of_real_roots (a := 0) (b := -3) (c := 2)
    (x := 1) (y := 1) (z := -2) (by norm_num) (by simpa using h)
  simpa only [radius_one, mul_one, show (1 : ℝ) - -2 = 3 by norm_num,
    show (-2 : ℝ) - 1 = -3 by norm_num] using he.2.2.2.2.2.2.1
