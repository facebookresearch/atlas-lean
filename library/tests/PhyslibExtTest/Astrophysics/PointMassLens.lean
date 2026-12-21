/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Astrophysics.PointMassLens
import Mathlib.Tactic.NormNum

/-! # A point-mass lens with `θ_E = 1` and a source at distance `3/2`

With `θ_E = 1` and `b = 3/2`, the square root `√(b² + 4 θ_E²) = √(9/4 + 4)` is `5/2`, so the
images sit at `t₊ = 2` and `t₋ = -1/2` along the source direction. The magnifications are
`(1 - 1/16)⁻¹ = 16/15` and `(1 - 16)⁻¹ = -1/15`: they sum to `1`, and their absolute values sum
to `17/15 = (u² + 2) / (u √(u² + 4))` at `u = 3/2`. -/

namespace Astrophysics.GravitationalLensing

private lemma sqrt_disc_three_halves : √((3 / 2 : ℝ) ^ 2 + 4 * 1 ^ 2) = 5 / 2 := by
  rw [show (3 / 2 : ℝ) ^ 2 + 4 * 1 ^ 2 = (5 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma tp_three_halves : ((3 / 2 : ℝ) + √((3 / 2) ^ 2 + 4 * 1 ^ 2)) / 2 = 2 := by
  rw [sqrt_disc_three_halves]
  norm_num

private lemma tm_three_halves : ((3 / 2 : ℝ) - √((3 / 2) ^ 2 + 4 * 1 ^ 2)) / 2 = -1 / 2 := by
  rw [sqrt_disc_three_halves]
  norm_num

private lemma norm_single_zero : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp

-- The two images of the source at `3/2` along the first axis.
example :
    {θ : EuclideanSpace ℝ (Fin 2) | θ ≠ 0 ∧
        θ - ((1 : ℝ) ^ 2 / ‖θ‖ ^ 2) • θ = (3 / 2 : ℝ) • EuclideanSpace.single 0 1} =
      {(2 : ℝ) • EuclideanSpace.single 0 1, (-1 / 2 : ℝ) • EuclideanSpace.single 0 1} := by
  obtain ⟨h1, -⟩ := pointMassLens_images_magnifications (θE := 1) one_pos
  obtain ⟨himg, -⟩ := h1 (3 / 2) (EuclideanSpace.single 0 1) (by norm_num) norm_single_zero
  simpa only [tp_three_halves, tm_three_halves] using himg

-- Their magnifications are `16/15` and `-1/15`.
example :
    (fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin 2) => θ - ((1 : ℝ) ^ 2 / ‖θ‖ ^ 2) • θ)
        ((2 : ℝ) • EuclideanSpace.single 0 1)).det⁻¹ = 16 / 15 ∧
      (fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin 2) => θ - ((1 : ℝ) ^ 2 / ‖θ‖ ^ 2) • θ)
        ((-1 / 2 : ℝ) • EuclideanSpace.single 0 1)).det⁻¹ = -1 / 15 := by
  obtain ⟨-, -, -, h4, -⟩ := pointMassLens_images_magnifications (θE := 1) one_pos
  obtain ⟨hp, hm, -⟩ := h4 (3 / 2) (EuclideanSpace.single 0 1) (by norm_num) norm_single_zero
  simp only [tp_three_halves, tm_three_halves] at hp hm
  exact ⟨by rw [hp]; norm_num, by rw [hm]; norm_num⟩

end Astrophysics.GravitationalLensing
