/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Lattice.DiscreteGaussianMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for the moment bounds of the discrete Gaussian

`Cslib.Crypto.DiscreteGaussian.discreteGaussian_moment_bounds` on the integer lattice `ℤ²` of
the Euclidean plane, with `ε = 1 / 2`, so that `ε / (1 - ε) = 1`, the width
`s = max 1 (2 η_{1/2}(ℤ²))`, the center `(1/3, 1/4)` and the unit vector `e₀`: every hypothesis
holds there, and the discrete Gaussian exists.
-/

namespace CSLibExtTest.Crypto.Lattice.DiscreteGaussianMoments

open Cslib.Crypto.DiscreteGaussian Cslib.Crypto.SmoothingParameter MeasureTheory

/-- The integer lattice `ℤ²` in the Euclidean plane. -/
private noncomputable abbrev L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

/-- A width that is at least `1` and at least twice the smoothing parameter `η_{1/2}(ℤ²)`. -/
private noncomputable abbrev s : ℝ := max 1 (2 * smoothingParameter L (1 / 2))

/-- The center `(1/3, 1/4)`. -/
private noncomputable abbrev c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 4]

/-- The first standard unit vector. -/
private noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private theorem s_pos : 0 < s := lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The discrete Gaussian `D_{ℤ², s, c}` exists. -/
example : ∃ D : PMF L, ∀ x : L,
    D x = ENNReal.ofReal (gaussianFunction s c (x : EuclideanSpace ℝ (Fin 2))) /
      gaussianMass s c (L : Set (EuclideanSpace ℝ (Fin 2))) :=
  (discreteGaussian_exists L s s_pos c).2.2

/-- With `ε = 1 / 2`, the mean of `⟪x - c, e₀⟫` is at most `s` in absolute value, its second
moment is within `s²` of `s² / (2π)`, `‖𝔼[x - c]‖² ≤ 2 s²` and
`𝔼 ‖x - c‖² ≤ (1 / π + 2) s²`. -/
example (D : PMF L)
    (hD : ∀ x : L, D x = ENNReal.ofReal (gaussianFunction s c (x : EuclideanSpace ℝ (Fin 2))) /
      gaussianMass s c (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    Integrable (fun x : L => (x : EuclideanSpace ℝ (Fin 2)) - c) D.toMeasure ∧
    |∫ x : L, inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - c) e₀ ∂D.toMeasure| ≤ s ∧
    |(∫ x : L, inner ℝ ((x : EuclideanSpace ℝ (Fin 2)) - c) e₀ ^ 2 ∂D.toMeasure) -
      s ^ 2 / (2 * Real.pi)| ≤ s ^ 2 ∧
    ‖∫ x : L, ((x : EuclideanSpace ℝ (Fin 2)) - c) ∂D.toMeasure‖ ^ 2 ≤ 2 * s ^ 2 ∧
    (∫ x : L, ‖(x : EuclideanSpace ℝ (Fin 2)) - c‖ ^ 2 ∂D.toMeasure) ≤
      (1 / Real.pi + 2) * s ^ 2 := by
  obtain ⟨h₀, -, h₁, h₂, h₃, h₄⟩ := discreteGaussian_moment_bounds L (1 / 2) (by norm_num)
    (by norm_num) s s_pos (le_max_right _ _) c e₀ (by simp [e₀]) D hD
  have hq : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hn : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hq, one_mul] at h₁ h₂
  refine ⟨h₀, h₁, h₂, ?_, ?_⟩
  · calc _ ≤ _ := h₃
      _ = 2 * s ^ 2 := by rw [hq, hn]; ring
  · calc _ ≤ _ := h₄
      _ = (1 / Real.pi + 2) * s ^ 2 := by rw [hq, hn]; ring

end CSLibExtTest.Crypto.Lattice.DiscreteGaussianMoments
