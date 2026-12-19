/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.DiagonalFlipAngles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
namespace EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := !₂[x, y]

private theorem angle_coords (a b c e f g : ℝ) :
    angle (pt a b) (pt c e) (pt f g) = Real.arccos
      (((a-c)*(f-c) + (b-e)*(g-e)) /
        (Real.sqrt ((a-c)^2+(b-e)^2) * Real.sqrt ((f-c)^2+(g-e)^2))) := by
  simp [angle, InnerProductGeometry.angle, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_eq, dotProduct, pt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_comm]

-- The four vertices form a diamond. Its sides have length 5. The horizontal diagonal
-- gives a smaller minimum angle than the vertical one, even though the former is longer.
private theorem diamond_scores :
    diagonalMinAngle (pt (-4) 0) (pt 4 0) (pt 0 3) (pt 0 (-3)) = Real.arccos (4/5) ∧
    diagonalMinAngle (pt 0 3) (pt 0 (-3)) (pt (-4) 0) (pt 4 0) = Real.arccos (3/5) := by
  norm_num [diagonalMinAngle, leastVertexAngle, angle_coords]
  constructor <;> apply Real.antitone_arccos <;> norm_num

example : diagonalMinAngle (pt (-4) 0) (pt 4 0) (pt 0 3) (pt 0 (-3)) <
    diagonalMinAngle (pt 0 3) (pt 0 (-3)) (pt (-4) 0) (pt 4 0) := by
  rw [diamond_scores.1, diamond_scores.2]
  exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

-- The reverse flip in the same quadrilateral does not improve the minimum.
example : ¬ diagonalMinAngle (pt 0 3) (pt 0 (-3)) (pt (-4) 0) (pt 4 0) <
    diagonalMinAngle (pt (-4) 0) (pt 4 0) (pt 0 3) (pt 0 (-3)) := by
  rw [diamond_scores.1, diamond_scores.2]
  exact not_lt.mpr (Real.antitone_arccos (by norm_num))

-- Four points on the unit circle: the two triangulations have equal scores, not a strict gain.
example : diagonalMinAngle (pt (-1) 0) (pt 1 0) (pt 0 1) (pt 0 (-1)) =
    diagonalMinAngle (pt 0 1) (pt 0 (-1)) (pt (-1) 0) (pt 1 0) := by
  norm_num [diagonalMinAngle, leastVertexAngle, angle_coords]

-- Independently check the metric side against the same diamond, without using the criterion.
private noncomputable def topTriangle : Affine.Triangle ℝ Plane where
  points := ![pt (-4) 0, pt 4 0, pt 0 3]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hv
    have hx := congrArg (fun v : Plane => v 0) hv
    have hy := congrArg (fun v : Plane => v 1) hv
    rw [Fin.sum_univ_three] at hw
    norm_num [pt] at hx hy
    have h₀ : w 0 = 0 := by linarith only [hw, hx, hy]
    have h₁ : w 1 = 0 := by linarith only [hw, h₀, hy]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hy

private theorem topCenter : topTriangle.circumcenter = pt 0 (-7/6) := by
  symm
  apply topTriangle.eq_circumcenter_of_dist_eq (r := dist (pt (-4) 0) (pt 0 (-7/6)))
  · rw [topTriangle.affineSpan_eq_top finrank_euclideanSpace_fin]
    trivial
  · intro i
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    fin_cases i <;> norm_num [topTriangle, pt, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq]

-- Below the horizontal diagonal, y = -3 is inside, y = -16/3 is on the circle, and -6 is outside.
example : dist (pt 0 (-3)) topTriangle.circumcenter < topTriangle.circumradius ∧
    dist (pt 0 (-16/3)) topTriangle.circumcenter = topTriangle.circumradius ∧
    topTriangle.circumradius < dist (pt 0 (-6)) topTriangle.circumcenter := by
  rw [← topTriangle.dist_circumcenter_eq_circumradius 0, topCenter]
  refine ⟨(sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_,
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_, (sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_⟩ <;>
    norm_num [topTriangle, pt, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

-- The interiors of the two diagonals really cross in the winning example.
example : (openSegment ℝ (pt (-4) 0) (pt 4 0) ∩ openSegment ℝ (pt 0 3) (pt 0 (-3))).Nonempty := by
  refine ⟨pt 0 0, ?_, ?_⟩ <;> refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
    ext i <;> fin_cases i <;> norm_num [pt]

end EuclideanGeometry
