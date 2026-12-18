/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.EllipseReflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-! Plain-import regressions for the ordinary and coincident-focus ellipse cases. -/

open EuclideanGeometry
open scoped RealInnerProductSpace

/-- Unequal foci on the real axis, at unequal distances from the boundary point. The direction
reflected from the tangent is the direction toward the second focus. -/
example :
    let u := NormedSpace.normalize ((0 : ℝ) - 3)
    let v := NormedSpace.normalize ((2 : ℝ) - 3)
    u + v ≠ 0 ∧ -u - (2 * inner ℝ (-u) (u + v) / ‖u + v‖ ^ 2) • (u + v) = v := by
  have h := ellipse_reflection_property (V := ℝ) (f₁ := 0) (f₂ := 2) (p := 3) (a := 2)
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
  dsimp only at h
  obtain ⟨_, _, hn, _, _, _, hreflect⟩ := h
  exact ⟨hn, hreflect⟩

/-- The circle case (both foci equal) also yields a nonzero normal and points distinct from both
foci. The strict-separation hypothesis does not assert unequal foci. -/
example : (1 : ℝ) ≠ 0 ∧
    NormedSpace.normalize ((0 : ℝ) - 1) + NormedSpace.normalize ((0 : ℝ) - 1) ≠ 0 := by
  have h := ellipse_reflection_property (V := ℝ) (f₁ := 0) (f₂ := 0) (p := 1) (a := 1)
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
  dsimp only at h
  exact ⟨h.1, h.2.2.1⟩

/-- The top of the planar ellipse with foci `(-3, 0)`, `(3, 0)` is `(0, 4)` for `a = 5`.
The angle statement applies to the horizontal tangent and its two opposite directions. -/
example :
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦ WithLp.toLp 2 ![x, y]
    let p := point 0 4
    let u := NormedSpace.normalize (point (-3) 0 - p)
    let v := NormedSpace.normalize (point 3 0 - p)
    InnerProductGeometry.angle (point 1 0) u = InnerProductGeometry.angle (-(point 1 0)) v := by
  dsimp only
  let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦ WithLp.toLp 2 ![x, y]
  have hd (x y s t : ℝ) : dist (point x y) (point s t) = √(|x - s| ^ 2 + |y - t| ^ 2) := by
    simp [point, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  have hs₃₆ : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = (6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  have hs₂₅ : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have h₁ : dist (point (-3) 0) (point 3 0) < 2 * (5 : ℝ) := by
    rw [hd]
    norm_num [hs₃₆]
  have h₂ : dist (point 0 4) (point (-3) 0) + dist (point 0 4) (point 3 0) = 2 * (5 : ℝ) := by
    rw [hd, hd]
    norm_num [hs₂₅]
  have h := ellipse_reflection_property h₁ h₂
  dsimp only at h
  obtain ⟨_, _, _, _, _, ha, _⟩ := h
  apply ha
  change ⟪NormedSpace.normalize (point (-3) 0 - point 0 4) +
    NormedSpace.normalize (point 3 0 - point 0 4), point 1 0⟫ = 0
  rw [NormedSpace.normalize, NormedSpace.normalize, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, ← dist_eq_norm, ← dist_eq_norm, hd, hd]
  norm_num [point, PiLp.inner_apply, Fin.sum_univ_two]
