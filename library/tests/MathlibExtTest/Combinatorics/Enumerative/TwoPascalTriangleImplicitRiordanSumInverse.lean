/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoPascalTriangleImplicitRiordanSumInverse

/-!
# Tests for inversion of an implicit Riordan array sum

Concrete instances of the inversion formula with nonconstant power series.

Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*,
Journal of Integer Sequences 28 (2025), Article 25.3.5.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TwoPascalTriangleImplicitRiordanSumInverse

open PowerSeries

-- Simple instance: `f = ψ = g = 1 + X`, `b = 1 + X^2`, `n = 2`.
-- All three `a_k` and all three kernel coefficients are nonzero.
example : (∑ k ∈ Finset.range (2 + 1),
    coeff (2 - k) (((1 + X) - X * derivative (1 + X : PowerSeries ℚ))
      * derivative (X * (1 + X)) * ((1 + X) * (1 + X) ^ (k + 1))⁻¹
      * (1 + X)⁻¹ ^ (2 + 1))
    * coeff k ((1 + X) * (1 + X) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + X)))) = 1 := by
  have hf : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by simp
  have h := MetaMathlibExt.implicit_riordan_sum_inverse
    (1 + X) (1 + X) (1 + X) (1 + X ^ 2 : PowerSeries ℚ) hf hf hf 2
  have hLHS : coeff 2 (1 + X ^ 2 : PowerSeries ℚ) = 1 := by
    simp [map_add, coeff_one]
  have h' : coeff 2 (1 + X ^ 2 : PowerSeries ℚ) = (∑ k ∈ Finset.range (2 + 1),
    coeff (2 - k) (((1 + X) - X * derivative (1 + X : PowerSeries ℚ))
      * derivative (X * (1 + X)) * ((1 + X) * (1 + X) ^ (k + 1))⁻¹
      * (1 + X)⁻¹ ^ (2 + 1))
    * coeff k ((1 + X) * (1 + X) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + X)))) := h
  rw [hLHS] at h'
  exact h'.symm

-- Non-degenerate instance with three distinct series: `f = 1 + X`,
-- `ψ = 1 + X + X^2`, `g = 1 + 2X`, `b = 1 + X^2`, `n = 2`.
-- The nonlinear `ψ` keeps the factor `ψ - Xψ'` non-constant.
example : (∑ k ∈ Finset.range (2 + 1),
    coeff (2 - k) (((1 + X + X ^ 2) - X * derivative (1 + X + X ^ 2 : PowerSeries ℚ))
      * derivative (X * (1 + 2 * X)) * ((1 + X) * (1 + X + X ^ 2) ^ (k + 1))⁻¹
      * (1 + 2 * X)⁻¹ ^ (2 + 1))
    * coeff k ((1 + X) * (1 + X + X ^ 2) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + 2 * X)))) = 1 := by
  have hf : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by simp
  have hψ : constantCoeff (1 + X + X ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  have hg : constantCoeff (1 + 2 * X : PowerSeries ℚ) ≠ 0 := by simp
  have h := MetaMathlibExt.implicit_riordan_sum_inverse
    (1 + X) (1 + X + X ^ 2) (1 + 2 * X) (1 + X ^ 2 : PowerSeries ℚ) hf hψ hg 2
  have hLHS : coeff 2 (1 + X ^ 2 : PowerSeries ℚ) = 1 := by
    simp [map_add, coeff_one]
  have h' : coeff 2 (1 + X ^ 2 : PowerSeries ℚ) = (∑ k ∈ Finset.range (2 + 1),
    coeff (2 - k) (((1 + X + X ^ 2) - X * derivative (1 + X + X ^ 2 : PowerSeries ℚ))
      * derivative (X * (1 + 2 * X)) * ((1 + X) * (1 + X + X ^ 2) ^ (k + 1))⁻¹
      * (1 + 2 * X)⁻¹ ^ (2 + 1))
    * coeff k ((1 + X) * (1 + X + X ^ 2) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + 2 * X)))) := h
  rw [hLHS] at h'
  exact h'.symm

-- Boundary instance `n = 0` with the same series.
example : (∑ k ∈ Finset.range (0 + 1),
    coeff (0 - k) (((1 + X) - X * derivative (1 + X : PowerSeries ℚ))
      * derivative (X * (1 + X)) * ((1 + X) * (1 + X) ^ (k + 1))⁻¹
      * (1 + X)⁻¹ ^ (0 + 1))
    * coeff k ((1 + X) * (1 + X) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + X)))) = 1 := by
  have hf : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by simp
  have h := MetaMathlibExt.implicit_riordan_sum_inverse
    (1 + X) (1 + X) (1 + X) (1 + X ^ 2 : PowerSeries ℚ) hf hf hf 0
  have hLHS : coeff 0 (1 + X ^ 2 : PowerSeries ℚ) = 1 := by
    simp [map_add, coeff_one]
  have h' : coeff 0 (1 + X ^ 2 : PowerSeries ℚ) = (∑ k ∈ Finset.range (0 + 1),
    coeff (0 - k) (((1 + X) - X * derivative (1 + X : PowerSeries ℚ))
      * derivative (X * (1 + X)) * ((1 + X) * (1 + X) ^ (k + 1))⁻¹
      * (1 + X)⁻¹ ^ (0 + 1))
    * coeff k ((1 + X) * (1 + X) ^ k
      * (1 + X ^ 2 : PowerSeries ℚ).subst (X * (1 + X)))) := h
  rw [hLHS] at h'
  exact h'.symm

end MathlibExtTest.Combinatorics.Enumerative.TwoPascalTriangleImplicitRiordanSumInverse
