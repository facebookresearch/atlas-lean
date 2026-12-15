/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Convex.JohnEllipsoid
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

open Matrix MeasureTheory Metric
open MathlibExt.Geometry.JohnEllipsoid

-- The image of the unit ball under the identity matrix and the zero translation is the unit ball.
example : unitBallImage (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  simp [mem_unitBallImage]

-- Doubling the unit ball in the plane multiplies the volume by `det (2 • 1) = 4`.
example (c : EuclideanSpace ℝ (Fin 2)) :
    volume (unitBallImage ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c) =
      ENNReal.ofReal 4 * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_unitBallImage]
  norm_num [Matrix.det_smul]

-- A diagonal matrix has the product of its diagonal entries as determinant, so this ellipse has
-- six times the volume of the unit disc.
example (c : EuclideanSpace ℝ (Fin 2)) :
    volume (unitBallImage (Matrix.diagonal ![2, 3]) c) =
      ENNReal.ofReal 6 * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_unitBallImage]
  norm_num [Matrix.det_diagonal, Fin.prod_univ_two]

-- The unit ball is its own maximal-volume ellipsoid: every ellipsoid inside it has at most its
-- volume.
example : IsMaximalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 0 := by
  have h : unitBallImage (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp [mem_unitBallImage]
  refine ⟨Matrix.PosDef.one, h.le, fun T' c' _ hsub => ?_⟩
  rw [h]
  exact measure_mono hsub

-- Uniqueness: every maximal ellipsoid of the unit ball is the unit ball itself.
example (T : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (h : IsMaximalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) T c) :
    T = 1 ∧ c = 0 := by
  have hmax : IsMaximalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 0 := by
    have h : unitBallImage (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      ext x
      simp [mem_unitBallImage]
    refine ⟨Matrix.PosDef.one, h.le, fun T' c' _ hsub => ?_⟩
    rw [h]
    exact measure_mono hsub
  have hK := john_ellipsoid 2 (by norm_num) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  exact hK.2.1 T 1 c 0 h hmax

-- Symmetry: a maximal ellipsoid of the origin-symmetric unit ball is centered at the origin.
example (T : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (h : IsMaximalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) T c) : c = 0 := by
  have hK := john_ellipsoid 2 (by norm_num) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  exact hK.2.2 (fun x hx => by simpa using hx) T c h

-- Existence for the unit ball in the line.
example : ∃ (T : Matrix (Fin 1) (Fin 1) ℝ) (c : EuclideanSpace ℝ (Fin 1)),
    IsMaximalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) T c :=
  (john_ellipsoid 1 le_rfl (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)).1
