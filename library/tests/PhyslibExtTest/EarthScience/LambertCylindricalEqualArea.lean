/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.LambertCylindricalEqualArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lambert cylindrical equal-area checks

Concrete consumers of `PhyslibExt.EarthScience.LambertCylindricalEqualArea`.

## i. Overview

Two non-degenerate cells. With `R = 1`, chart offset `c = -π`, central meridian `lam₀ = 0`,
latitudes `φ₁ = -π/4`, `φ₂ = π/4` and longitudes `lam₁ = 0`, `lam₂ = π/2`, the patch area and
the rectangle area both equal `√2 * π / 2`; the projection read on the patch reads `L` on
`D`, maps the patch bijectively onto the rectangle, and sends the patch point over the
interior point `(π/6, π/4)` to `(π/4, 1/2)`; the Jacobian is nonzero there; and the patch is
injective on two distinct interior points. With `R = 2`, `c = 0`, `lam₀ = π`,
`φ₁ = -π/6`, `φ₂ = π/6`, `lam₁ = π/2`, `lam₂ = π`, the common area is `2 * π`, hence positive.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Concrete checks

## iv. References

- `PhyslibExt.EarthScience.LambertCylindricalEqualArea`
-/

namespace PhyslibExtTest.EarthScience.LambertCylindricalEqualArea

open MeasureTheory

/-- Cell A (`R = 1`, equatorial band `±π/4`, longitudes `0` to `π/2`): the patch area is
`√2 * π / 2`. -/
example : (∫ p in Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2),
    ‖(WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2
        ![1 * Real.cos q.1 * Real.cos q.2, 1 * Real.cos q.1 * Real.sin q.2,
          1 * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2
        ![1 * Real.cos q.1 * Real.cos q.2, 1 * Real.cos q.1 * Real.sin q.2,
          1 * Real.sin q.1]) p (0, 1)))) :
      EuclideanSpace ℝ (Fin 3))‖ ∂(volume.prod volume))
    = Real.sqrt 2 * Real.pi / 2 := by
  obtain ⟨-, _, _, _, _, _, heq, hform, _⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      1 (-Real.pi) 0 (-(Real.pi / 4)) (Real.pi / 4) 0 (Real.pi / 2)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h := heq.trans hform
  rw [Real.sin_neg, Real.sin_pi_div_four] at h
  exact h.trans (by ring)

/-- Cell A: the projection read on the patch reads `L` on `D`, maps the patch bijectively
onto the rectangle, and sends the patch point over the interior `(π/6, π/4)` to `(π/4, 1/2)`.
-/
example : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ,
    (∀ p ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2),
      F ((fun p : ℝ × ℝ => WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
        1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]) p)
        = (1 * (p.2 - 0), 1 * Real.sin p.1)) ∧
    Set.BijOn F
      ((fun p : ℝ × ℝ => WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
        1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]) ''
        (Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2)))
      (Set.Icc (1 * (0 - 0)) (1 * (Real.pi / 2 - 0)) ×ˢ
        Set.Icc (1 * Real.sin (-(Real.pi / 4))) (1 * Real.sin (Real.pi / 4))) ∧
    F ((fun p : ℝ × ℝ => WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
      1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]) (Real.pi / 6, Real.pi / 4))
      = (Real.pi / 4, 1 / 2) := by
  obtain ⟨-, _, _, _, _, ⟨F, hF, hBij⟩, _, _, _⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      1 (-Real.pi) 0 (-(Real.pi / 4)) (Real.pi / 4) 0 (Real.pi / 2)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hmem : (Real.pi / 6, Real.pi / 4) ∈
      Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  refine ⟨F, hF, hBij, ?_⟩
  rw [hF _ hmem]
  show (1 * (Real.pi / 4 - 0), 1 * Real.sin (Real.pi / 6)) = (Real.pi / 4, 1 / 2)
  rw [Real.sin_pi_div_six]
  congr 1
  · ring
  · norm_num

/-- Cell A: the Jacobian is nonzero at the interior point `(π/6, π/4)`. -/
example : ‖(WithLp.toLp 2 (crossProduct
    (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2
      ![1 * Real.cos q.1 * Real.cos q.2, 1 * Real.cos q.1 * Real.sin q.2,
        1 * Real.sin q.1]) (Real.pi / 6, Real.pi / 4) (1, 0)))
    (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2
      ![1 * Real.cos q.1 * Real.cos q.2, 1 * Real.cos q.1 * Real.sin q.2,
        1 * Real.sin q.1]) (Real.pi / 6, Real.pi / 4) (0, 1)))) :
    EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := by
  obtain ⟨-, _, _, hreg, _, _, _, _, _⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      1 (-Real.pi) 0 (-(Real.pi / 4)) (Real.pi / 4) 0 (Real.pi / 2)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact hreg _ ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Cell A: the patch takes distinct values at the interior points `(0, π/4)` and
`(0, π/3)`. -/
example : (fun p : ℝ × ℝ => WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
    1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]) (0, Real.pi / 4) ≠
    (fun p : ℝ × ℝ => WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
      1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]) (0, Real.pi / 3) := by
  obtain ⟨-, _, hinj, _, _, _, _, _, _⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      1 (-Real.pi) 0 (-(Real.pi / 4)) (Real.pi / 4) 0 (Real.pi / 2)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hmem1 : (0, Real.pi / 4) ∈
      Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hmem2 : (0, Real.pi / 3) ∈
      Set.Icc (-(Real.pi / 4)) (Real.pi / 4) ×ˢ Set.Icc 0 (Real.pi / 2) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hne : ((0 : ℝ), Real.pi / 4) ≠ ((0 : ℝ), Real.pi / 3) := by
    intro hcon
    have hpi : Real.pi / 4 = Real.pi / 3 := congrArg Prod.snd hcon
    linarith [Real.pi_pos, hpi]
  exact fun hcon => hne (hinj hmem1 hmem2 hcon)

/-- Cell B (`R = 2`, central meridian `π`, band `±π/6`, longitudes `π/2` to `π`): the rectangle
area is `2 * π`. -/
example : volume.real
    (Set.Icc (2 * (Real.pi / 2 - Real.pi)) (2 * (Real.pi - Real.pi)) ×ˢ
      Set.Icc (2 * Real.sin (-(Real.pi / 6))) (2 * Real.sin (Real.pi / 6)))
    = 2 * Real.pi := by
  obtain ⟨-, _, _, _, _, _, _, hform, _⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      2 0 Real.pi (-(Real.pi / 6)) (Real.pi / 6) (Real.pi / 2) Real.pi
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hform, Real.sin_neg, Real.sin_pi_div_six]
  ring

/-- Cell B: the rectangle area is positive. -/
example : 0 < volume.real
    (Set.Icc (2 * (Real.pi / 2 - Real.pi)) (2 * (Real.pi - Real.pi)) ×ˢ
      Set.Icc (2 * Real.sin (-(Real.pi / 6))) (2 * Real.sin (Real.pi / 6))) := by
  obtain ⟨-, _, _, _, _, _, _, hform, hpos⟩ :=
    PhyslibExt.EarthScience.lambert_cylindrical_equal_area
      2 0 Real.pi (-(Real.pi / 6)) (Real.pi / 6) (Real.pi / 2) Real.pi
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hform]
  exact hpos

end PhyslibExtTest.EarthScience.LambertCylindricalEqualArea
