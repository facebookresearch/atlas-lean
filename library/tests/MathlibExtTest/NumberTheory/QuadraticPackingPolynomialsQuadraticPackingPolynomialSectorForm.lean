/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticPackingPolynomialsQuadraticPackingPolynomialSectorForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests for the sector form of quadratic packing polynomials

The slope-twelve-sevenths example tests the polynomial identity, positive leading coefficient,
vanishing discriminant, and slope formula together.
-/

open MetaMathlibExt

private noncomputable def packingExample (x y : ℝ) : ℝ :=
  6 * (x - y / 2) * (x - y / 2 - 3 / 2) + x + y + 2

private theorem packingExample_isPacking :
    IsQuadraticPackingPolynomial (sectorLatticePoints ((12 : ℝ) / 7)) packingExample := by
  apply (isQuadraticPackingPolynomial_image_shear_iff (1 / 2)).mp
  convert isQuadraticPackingPolynomial_sheared_example_twelve_sevenths using 1
  funext x y
  dsimp [packingExample]
  ring

example : ∃ A B C D E F : ℤ,
    (∀ x y, packingExample x y =
      (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
        D * x + E * y + F) ∧
    0 < A ∧ B ^ 2 = A * C ∧ (12 : ℝ) / 7 = (A : ℝ) / (1 - B) := by
  exact quadraticPackingPolynomial_sector_form (by norm_num) packingExample_isPacking

example : ∃ A B C D E F : ℤ,
    A = 12 ∧ B = -6 ∧ C = 3 ∧ D = -2 ∧ E = 7 ∧ F = 2 ∧
      (∀ x y, packingExample x y =
        (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
          D * x + E * y + F) ∧
      0 < A ∧ B ^ 2 = A * C ∧ (12 : ℝ) / 7 = (A : ℝ) / (1 - B) := by
  obtain ⟨A, B, C, D, E, F, hform, hA, hdisc, hslope⟩ :=
    quadraticPackingPolynomial_sector_form (by norm_num) packingExample_isPacking
  have h₀ := hform 0 0
  have h₁ := hform 1 0
  have h₂ := hform 2 0
  have h₃ := hform 0 1
  have h₄ := hform 0 2
  have h₅ := hform 1 1
  norm_num [packingExample] at h₀ h₁ h₂ h₃ h₄ h₅
  have hF : F = 2 := by exact_mod_cast h₀.symm
  have hD : D = -2 := by
    have : (D : ℝ) = -2 := by linarith
    exact_mod_cast this
  have hE : E = 7 := by
    have : (E : ℝ) = 7 := by linarith
    exact_mod_cast this
  have hAA : A = 12 := by
    have : (A : ℝ) = 12 := by linarith
    exact_mod_cast this
  have hC : C = 3 := by
    have : (C : ℝ) = 3 := by linarith
    exact_mod_cast this
  have hB : B = -6 := by
    have : (B : ℝ) = -6 := by linarith
    exact_mod_cast this
  exact ⟨A, B, C, D, E, F, hAA, hB, hC, hD, hE, hF, hform, hA, hdisc, hslope⟩
