/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Areas of triangles in the Euclidean plane

This file proves the determinant formula for the area of a planar triangle and computes the
volume of the closed unit square.
-/

@[expose] public section

namespace MetaMathlibExt

open MeasureTheory Set
open scoped Pointwise

local notation "euclideanPlaneBasis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Determinant formula for the area of a triangle.** Write $x = (x_1, x_2)$ for the
coordinates of a point $x$ of the Euclidean plane $\mathbb{R}^2$. For all points $a, b, c$ in
$\mathbb{R}^2$, the Lebesgue measure (area) of the convex hull of $\{a, b, c\}$, as a real
number, equals $\frac{1}{2}\,\lvert (b_1 - a_1)(c_2 - a_2) - (b_2 - a_2)(c_1 - a_1) \rvert$. -/
theorem _root_.MeasureTheory.toReal_volume_convexHull_triangle
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ
      ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      |(b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0| / 2 := by
  -- Compute the area of the unit right triangle at the origin.
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Matrix.vecCons 0 euclideanPlaneBasis, by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
        ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
      simpa [Function.comp_def, finSuccAboveEquiv_apply, -EuclideanSpace.basisFun_apply] using
        (euclideanPlaneBasis).toBasis.linearIndependent⟩
  have harea : (volume t.closedInterior).toReal = 1 / 2 := by
    rw [← Measure.real_def, ← t.volume_eq_volume_real_closedInterior (by simp),
      t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
    simp [t, EuclideanGeometry.angle, InnerProductGeometry.angle, EuclideanSpace.inner_single_left,
      one_div]
  -- The map sending the coordinate vectors to the two edges may be singular.
  let f := (euclideanPlaneBasis).toBasis.constr ℝ ![b - a, c - a]
  have himage : a +ᵥ (f '' t.closedInterior) = convexHull ℝ {a, b, c} := by
    rw [← t.convexHull_eq_closedInterior, LinearMap.image_convexHull, ← convexHull_vadd]
    have hf : f ∘ euclideanPlaneBasis = ![b - a, c - a] :=
      funext ((euclideanPlaneBasis).toBasis.constr_basis ℝ _)
    simp [t, ← Set.range_comp, hf, -Set.union_singleton, Set.singleton_union, Set.vadd_set_insert]
  rw [← himage, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), harea,
    ← LinearMap.det_toMatrix (euclideanPlaneBasis).toBasis, Matrix.det_fin_two]
  simp [f, LinearMap.toMatrix_apply, mul_comm, div_eq_mul_inv]

private lemma unitSquare_eq_parallelepiped :
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} =
      parallelepiped euclideanPlaneBasis := by
  rw [show parallelepiped euclideanPlaneBasis =
      parallelepiped (euclideanPlaneBasis).toBasis from rfl,
    parallelepiped_basis_eq]
  ext x
  simp

/-- **Area of the unit square.** The closed unit square
$\{x \in \mathbb{R}^2 : 0 \le x_1 \le 1 \text{ and } 0 \le x_2 \le 1\}$ in the Euclidean plane has
Lebesgue measure (area) $1$. -/
theorem _root_.MeasureTheory.volume_unitSquare :
    volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} = 1 := by
  rw [unitSquare_eq_parallelepiped]
  exact (euclideanPlaneBasis).volume_parallelepiped

end MetaMathlibExt
