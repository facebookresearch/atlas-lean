/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WeightedL2Faddeev

open MeasureTheory Complex MathlibExt.Analysis.PDE.WeightedL2Faddeev
open scoped SchwartzMap

-- The weighted space is a complete inner product space over the complex numbers.
noncomputable example (d : ℕ) (δ : ℝ) : InnerProductSpace ℂ (weightedL2 d δ) := inferInstance

example (d : ℕ) (δ : ℝ) : CompleteSpace (weightedL2 d δ) := inferInstance

-- With weight one, the squared norm is the integral of $(1 + |x|^2) |f(x)|^2$.
example (f : weightedL2 2 1) : ‖f‖ ^ 2 = ∫ x, (1 + ‖x‖ ^ 2) * ‖f x‖ ^ 2 := by
  rw [norm_weightedL2, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  simp only [Real.rpow_one]

-- The conjugated Laplacian of the zero function vanishes.
example (ζ : Fin 3 → ℂ) : conjugatedLaplacian ζ 0 = 0 := by
  funext x
  rw [conjugatedLaplacian_apply]
  simp

-- For $\zeta = (1, i)$ the symbol vanishes at $\xi = (0, -2)$, a point of its zero sphere.
example : faddeevSymbol ![1, I] (EuclideanSpace.single 1 (-2)) = 0 := by
  rw [faddeevSymbol_apply]
  simp [Fin.sum_univ_two]
  rw [show (2 * I * (I * 2) : ℂ) = 4 * (I * I) by ring, I_mul_I]
  norm_num

-- $\zeta = (1, i)$ is a nonzero null vector, and Faddeev's inverse sends zero to zero.
example (x : EuclideanSpace ℝ (Fin 2)) :
    faddeevInverse ⟨![1, I], by
      refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
      simp [Fin.sum_univ_two]⟩ 0 x = 0 := by
  rw [faddeevInverse_apply]
  simp

-- A nonzero null vector forces at least two coordinates.
example {ζ : Fin 1 → ℂ} (hζ : ζ ≠ 0) : ∑ j, ζ j ^ 2 ≠ 0 :=
  fun h => absurd (two_le_of_ne_zero_of_sum_sq_eq_zero hζ h) (by norm_num)
