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

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Geometry.Euclidean.SimplexVolumeDeterminant

/-!
# Areas of triangles in the Euclidean plane

This file proves the determinant formula for the area of a planar triangle and computes the
volume of the closed unit square.
-/

@[expose] public section

namespace MetaMathlibExt

open MeasureTheory Set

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
  have hvol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [← hvol.symm.measure_preimage_equiv, ← MeasurableEquiv.image_eq_preimage_symm,
    MeasurableEquiv.coe_toLp_symm,
    IsLinearMap.image_convexHull (f := @WithLp.ofLp 2 (Fin 2 → ℝ))
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).isLinear]
  simpa [Matrix.det_fin_two, Nat.factorial, mul_comm, -Set.union_singleton, Set.singleton_union,
    Set.insert_comm] using congrArg ENNReal.toReal
      (volume_convexHull_fin_succ_eq_det (n := 2) (by decide) ![a.ofLp, b.ofLp, c.ofLp])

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
